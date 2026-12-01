// released under BSD 3-Clause License

//! Translates a patronus [`TransitionSystem`] into Lean source code.

use baa::BitVecOps;
use patronus::expr::{
    ArrayType, Context, Expr, ExprRef, ForEachChild, Type, TypeCheck, count_expr_uses,
};
use patronus::system::TransitionSystem;
use rustc_hash::{FxHashMap, FxHashSet};

pub mod cosim;
mod utils;
use std::io::Write;
use utils::escape_name;
pub use utils::{InputNames, StateNames, signal_names};

struct EnvBase<'a> {
    state: (&'a str, &'a FxHashSet<String>),
    input: (&'a str, &'a FxHashSet<String>),
}

struct Env<'a> {
    state: (&'a str, &'a FxHashSet<String>),
    input: (&'a str, &'a FxHashSet<String>),
    bound: &'a FxHashMap<ExprRef, String>,
}

/// Translate BTOR expression into Lean expression string
fn translate_expr(ctx: &Context, expr: ExprRef, env: &Env) -> String {
    // Return bound expression name, if available
    if let Some(name) = env.bound.get(&expr) {
        return name.clone();
    }

    let t = |e: ExprRef| translate_expr(ctx, e, env);
    match &ctx[expr] {
        Expr::BVLiteral(lit) => {
            let width = lit.width();
            let value = lit.get(ctx);
            let dec = value.to_dec_str();
            format!("{dec}#{width}")
        }
        Expr::ArrayConstant { e, index_width, .. } => {
            let e_str = t(*e);
            format!("(BVArray.const (iw := {index_width}) {e_str})")
        }
        Expr::BVSymbol { name, .. } | Expr::ArraySymbol { name, .. } => {
            let name = ctx[name.to_owned()].clone();
            let prefix = if env.state.1.contains(&name) {
                env.state.0
            } else if env.input.1.contains(&name) {
                env.input.0
            } else {
                panic!("symbol must be state or input")
            };
            let esc_name = escape_name(name);
            format!("{prefix}.{esc_name}")
        }
        Expr::BVZeroExt { e, by: _, width } => {
            let e_str = t(*e);
            format!("(BitVec.zeroExtend {width} {e_str})")
        }
        Expr::BVSignExt { e, by: _, width } => {
            let e_str = t(*e);
            format!("(BitVec.signExtend {width} {e_str})")
        }
        Expr::BVSlice { e, hi, lo } => {
            let e_str = t(*e);
            format!("(BitVec.extractLsb {hi} {lo} {e_str})")
        }
        Expr::BVConcat(a, b, _) => {
            let (a_str, b_str) = (t(*a), t(*b));
            format!("(BitVec.append {a_str} {b_str})")
        }
        Expr::BVAdd(a, b, _) => {
            let (a_str, b_str) = (t(*a), t(*b));
            format!("({a_str} + {b_str})")
        }
        Expr::BVSub(a, b, _) => {
            let (a_str, b_str) = (t(*a), t(*b));
            format!("({a_str} - {b_str})")
        }
        Expr::BVMul(a, b, _) => {
            let (a_str, b_str) = (t(*a), t(*b));
            format!("({a_str} * {b_str})")
        }
        Expr::BVUnsignedDiv(a, b, _) => {
            let (a_str, b_str) = (t(*a), t(*b));
            // SMT-LIB semantics: division by zero yields all ones (Lean's `/` yields 0)
            format!("(BitVec.smtUDiv {a_str} {b_str})")
        }
        Expr::BVSignedDiv(a, b, _) => {
            let (a_str, b_str) = (t(*a), t(*b));
            // SMT-LIB semantics for division by zero (Lean's `sdiv` yields 0)
            format!("(BitVec.smtSDiv {a_str} {b_str})")
        }
        Expr::BVSignedMod(a, b, _) => {
            let (a_str, b_str) = (t(*a), t(*b));
            format!("(BitVec.smod {a_str} {b_str})")
        }
        Expr::BVUnsignedRem(a, b, _) => {
            let (a_str, b_str) = (t(*a), t(*b));
            format!("(BitVec.umod {a_str} {b_str})")
        }
        Expr::BVSignedRem(a, b, _) => {
            let (a_str, b_str) = (t(*a), t(*b));
            format!("(BitVec.srem {a_str} {b_str})")
        }
        Expr::BVEqual(a, b) => {
            let (a_str, b_str) = (t(*a), t(*b));
            format!("(BitVec.ofBool ({a_str} == {b_str}))")
        }
        Expr::BVAnd(a, b, _width) => {
            let (a_str, b_str) = (t(*a), t(*b));
            format!("({a_str} &&& {b_str})")
        }
        Expr::BVOr(a, b, _width) => {
            let (a_str, b_str) = (t(*a), t(*b));
            format!("({a_str} ||| {b_str})")
        }
        Expr::BVXor(a, b, _) => {
            let (a_str, b_str) = (t(*a), t(*b));
            format!("({a_str} ^^^ {b_str})")
        }
        Expr::BVShiftLeft(e, shamt, _) => {
            let (e_str, shamt_str) = (t(*e), t(*shamt));
            format!("({e_str} <<< ({shamt_str}).toNat)")
        }
        Expr::BVShiftRight(e, shamt, _) => {
            let (e_str, shamt_str) = (t(*e), t(*shamt));
            format!("(BitVec.ushiftRight {e_str} ({shamt_str}).toNat)")
        }
        Expr::BVArithmeticShiftRight(e, shamt, _) => {
            let (e_str, shamt_str) = (t(*e), t(*shamt));
            // NOTE: `>>>` on `BitVec` is a logical shift in Lean
            format!("(BitVec.sshiftRight {e_str} ({shamt_str}).toNat)")
        }
        Expr::BVGreater(a, b) => {
            let (a_str, b_str) = (t(*a), t(*b));
            format!("(BitVec.ofBool (BitVec.ult {b_str} {a_str}))")
        }
        Expr::BVGreaterSigned(a, b, _) => {
            let (a_str, b_str) = (t(*a), t(*b));
            format!("(BitVec.ofBool (BitVec.slt {b_str} {a_str}))")
        }
        Expr::BVGreaterEqual(a, b) => {
            let (a_str, b_str) = (t(*a), t(*b));
            format!("(BitVec.ofBool (BitVec.ule {b_str} {a_str}))")
        }
        Expr::BVGreaterEqualSigned(a, b, _) => {
            let (a_str, b_str) = (t(*a), t(*b));
            format!("(BitVec.ofBool (BitVec.sle {b_str} {a_str}))")
        }
        Expr::BVIte { cond, tru, fals } | Expr::ArrayIte { cond, tru, fals } => {
            let cond_str = {
                let cond_str = t(*cond);
                format!("({cond_str} == 1#1)")
            };
            let (tru_str, fals_str) = (t(*tru), t(*fals));

            format!("(if {cond_str} then {tru_str} else {fals_str})")
        }
        Expr::BVImplies(a, b) => {
            let (a_str, b_str) = (t(*a), t(*b));
            format!("(~~~({a_str}) ||| {b_str})")
        }
        Expr::BVNot(e, _) => {
            let e_str = t(*e);
            format!("(~~~{e_str})")
        }
        Expr::BVNegate(e, _) => {
            let e_str = t(*e);
            format!("(-{e_str})")
        }
        Expr::BVArrayRead { array, index, .. } => {
            let (a_str, i_str) = (t(*array), t(*index));
            format!("(BVArray.read {a_str} {i_str})")
        }
        Expr::ArrayStore { array, index, data } => {
            let (a_str, i_str, d_str) = (t(*array), t(*index), t(*data));
            format!("(BVArray.write {a_str} {i_str} {d_str})")
        }
        Expr::ArrayEqual(a, b) => {
            let (a_str, b_str) = (t(*a), t(*b));
            format!("(BitVec.ofBool (BVArray.equals {a_str} {b_str}))")
        }
    }
}

/// Return every node reachable from `roots`, each exactly once
/// with every node appearing after all of its children
/// (i.e. post-order traversal of expresion graph)
fn post_order(ctx: &Context, roots: &[ExprRef]) -> Vec<ExprRef> {
    let mut order = vec![];
    let mut visited: FxHashSet<ExprRef> = FxHashSet::default();
    // (node, all_children_pushed)
    let mut worklist: Vec<(ExprRef, bool)> = roots.iter().rev().map(|&r| (r, false)).collect();
    let mut children: Vec<ExprRef> = vec![];

    while let Some((e, children_pushed)) = worklist.pop() {
        if children_pushed {
            // All children have been pushed, so safe to push `e`
            order.push(e);
            continue;
        }
        if !visited.insert(e) {
            // Already explored this node
            continue;
        }
        // First visit for node: come back to `e` after children
        // have been processed
        worklist.push((e, true));
        children.clear();
        ctx[e].collect_children(&mut children);
        for &c in children.iter().rev() {
            if !visited.contains(&c) {
                worklist.push((c, false));
            }
        }
    }

    order
}

/// Return Lean type string given a BV/Array type
fn lean_type(typ: &Type) -> String {
    match typ {
        Type::BV(width) => format!("BitVec {width}"),
        Type::Array(ArrayType {
            index_width,
            data_width,
        }) => format!("BVArray {index_width} {data_width}"),
    }
}

/// Create `let` bindings for shared subexpressions
fn emit_lets(
    ctx: &Context,
    roots: &[ExprRef],
    env_base: &EnvBase,
    out: &mut impl Write,
) -> std::io::Result<FxHashMap<ExprRef, String>> {
    let uses = count_expr_uses(ctx, roots.to_vec());
    let mut bound: FxHashMap<ExprRef, String> = FxHashMap::default();

    for e in post_order(ctx, roots) {
        let node = &ctx[e];
        if uses[e] >= 2 && !node.is_symbol() && !node.is_bv_lit() {
            let body = translate_expr(
                ctx,
                e,
                &Env {
                    bound: &bound,
                    state: env_base.state,
                    input: env_base.input,
                },
            );
            let name = format!("t{}", bound.len());
            writeln!(
                out,
                "    let {name} : {} := {body}",
                lean_type(&e.get_type(ctx))
            )?;
            bound.insert(e, name);
        }
    }
    Ok(bound)
}

/// Translate stateful elements into Lean `structure` text
fn translate_system(
    ctx: &Context,
    sys: &TransitionSystem,
    sys_name: &str,
    out: &mut impl Write,
) -> std::io::Result<()> {
    let (state_names, input_list) = signal_names(ctx, sys);

    writeln!(out, "structure State where")?;
    for (state, name) in state_names.iter() {
        let esc_name = escape_name(name.clone());
        match state.symbol.get_type(ctx) {
            Type::BV(width) => writeln!(out, "  {esc_name} : BitVec {width}")?,
            Type::Array(av) => {
                let (iw, dw) = (av.index_width, av.data_width);
                writeln!(out, "  {esc_name} : BVArray {iw} {dw}")?
            }
        };
    }
    writeln!(out)?;

    writeln!(out, "structure Input where")?;
    for (input, name) in input_list.iter() {
        // NOTE: arrays are ignored for now
        let esc_name = escape_name(name.clone());
        match input.get_type(ctx) {
            Type::BV(width) => writeln!(out, "  {esc_name} : BitVec {width}")?,
            Type::Array(av) => {
                let (iw, dw) = (av.index_width, av.data_width);
                writeln!(out, "  {esc_name} : BVArray {iw} {dw}")?
            }
        };
    }
    writeln!(out)?;

    let input_names: FxHashSet<String> = input_list.iter().map(|(_, n)| n.clone()).collect();
    let state_set: FxHashSet<String> = state_names.iter().map(|(_, n)| n.clone()).collect();
    // `$next` inputs of states without a transition, keyed by the state's symbol
    let next_less = utils::no_next_state_set(sys);
    let next_input_names: FxHashMap<ExprRef, String> = input_list
        .iter()
        .filter(|(e, _)| next_less.contains(e))
        .cloned()
        .collect();

    let init_base = EnvBase {
        state: ("o", &state_set),
        input: ("i", &input_names),
    };
    let base = EnvBase {
        state: ("s", &state_set),
        input: init_base.input,
    };

    writeln!(out, "def {sys_name}_sys : TransSys State Input State := {{")?;

    // Write initial state function
    writeln!(out, "  init := fun (o : State) (i : Input) => (")?;

    // Get all top-level expressions for initial states
    let init_roots: Vec<ExprRef> = state_names
        .iter()
        .filter_map(|(state, _)| state.init)
        .collect();
    let init_lets = emit_lets(ctx, &init_roots, &init_base, out)?;

    let init_env = Env {
        state: init_base.state,
        input: init_base.input,
        bound: &init_lets,
    };

    writeln!(out, "    {{")?;
    for (state, name) in state_names.iter() {
        let esc_name = escape_name(name.clone());
        if let Some(init) = state.init {
            // State has explicit initial expression
            let init_str = translate_expr(ctx, init, &init_env);
            writeln!(out, "      {esc_name} := {init_str}")?;
        } else {
            // State has no explicit initial expression: let oracle decide
            writeln!(out, "      {esc_name} := o.{esc_name}")?;
        }
    }
    writeln!(out, "    }}")?;
    writeln!(out, "  ),")?;

    // Write next-state function
    writeln!(out, "  next := fun (s : State) (i : Input) => (")?;

    // Get all top-level expressions for next-states
    let next_roots: Vec<ExprRef> = state_names
        .iter()
        .filter_map(|(state, _)| state.next)
        .collect();
    let next_lets = emit_lets(ctx, &next_roots, &base, out)?;

    let next_env = Env {
        state: base.state,
        input: base.input,
        bound: &next_lets,
    };

    writeln!(out, "    {{")?;
    for (state, name) in state_names.iter() {
        let esc_name = escape_name(name.clone());
        if let Some(next) = state.next {
            // State has explicit transition
            let next_str = translate_expr(ctx, next, &next_env);
            writeln!(out, "      {esc_name} := {next_str}")?;
        } else {
            // State has no transition: next value is chosen freely through its `$next` input
            let next_input = escape_name(next_input_names[&state.symbol].clone());
            writeln!(out, "      {esc_name} := i.{next_input}")?;
        }
    }
    writeln!(out, "    }}")?;
    writeln!(out, "  ),")?;

    // Write constraint function
    writeln!(out, "  constraint := fun (s : State) (i : Input) => (")?;

    let cons_lets = emit_lets(ctx, &sys.constraints, &base, out)?;
    let cons_env = Env {
        state: base.state,
        input: base.input,
        bound: &cons_lets,
    };

    write!(out, "    true")?;
    for &cons in sys.constraints.iter() {
        let cons_str = translate_expr(ctx, cons, &cons_env);
        write!(out, " && ({cons_str} == 1#1)")?;
    }
    writeln!(out)?;
    writeln!(out, "  ),")?;

    // Write bad state function
    writeln!(out, "  bad := fun (s : State) (i : Input) => (")?;

    let bad_lets = emit_lets(ctx, &sys.bad_states, &base, out)?;
    let bad_env = Env {
        state: base.state,
        input: base.input,
        bound: &bad_lets,
    };

    write!(out, "    false")?;
    for &bad in sys.bad_states.iter() {
        let bad_str = translate_expr(ctx, bad, &bad_env);
        write!(out, " || ({bad_str} == 1#1)")?;
    }
    writeln!(out)?;
    writeln!(out, "  )")?;
    writeln!(out, "}}")?;

    // Write top-level safety theorems
    writeln!(out)?;
    writeln!(
        out,
        "theorem {sys_name}_safe : {sys_name}_sys.safe := by sorry"
    )?;
    writeln!(out)?;
    writeln!(
        out,
        "theorem {sys_name}_trace_safe : trace_safe {sys_name}_sys := by sorry"
    )
}

/// Translate `sys` into Lean and returns the source as a string
pub fn translate_to_str(ctx: &Context, sys: &TransitionSystem) -> String {
    let mut buf = Vec::new();
    translate(ctx, sys, &mut buf).expect("writing to an in-memory buffer cannot fail");
    String::from_utf8(buf).expect("generated Lean is valid UTF-8")
}

/// Translate `sys` into Lean and writes the source to `out`
pub fn translate(
    ctx: &Context,
    sys: &TransitionSystem,
    out: &mut impl Write,
) -> std::io::Result<()> {
    let sys_name = if sys.name.is_empty() {
        String::from("System")
    } else {
        let name = sys.name.as_str();
        name.replace(|c: char| !c.is_alphanumeric(), "_")
    };
    let sys_name = if sys_name.chars().next().unwrap().is_numeric() {
        format!("System_{sys_name}")
    } else {
        sys_name
    };

    writeln!(out, "-- generated by patronus-lean")?;
    writeln!(out)?;
    writeln!(out, "import HwFormal.TransSys")?;
    writeln!(out, "import HwFormal.Trace")?;
    writeln!(out, "import HwFormal.BVArray")?;
    writeln!(out)?;
    writeln!(out, "namespace {sys_name}")?;
    writeln!(out)?;
    translate_system(ctx, sys, sys_name.as_str(), out)?;
    writeln!(out)?;
    writeln!(out, "end {sys_name}")?;
    Ok(())
}
