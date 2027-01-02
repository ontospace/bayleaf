//! Constructor coverage and structural induction in recursive lemmas.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn check(source: &str, expected: ExitValue, diagnostics: &str) {
    let options = parse_cli_args([
        "verify",
        "--stdin",
        "--no-cache",
        "--verification-time-limit:10",
    ])
    .expect("verification options");
    let mut out = Vec::new();
    let code = run_with_options(&options, Some(source.to_owned()), &mut out);
    let output = String::from_utf8(out).expect("diagnostics");
    assert_eq!(code, expected, "{output}");
    assert_eq!(output, diagnostics);
}

#[test]
fn reconstruction_uses_the_constructor_selected_by_inequality() {
    let source = r"datatype Tree = Empty | Fork(x: int, left: Tree, right: Tree)

lemma Reconstruct(t: Tree)
  requires t != Empty
  ensures t == Fork(t.x, t.left, t.right)
{}
";
    check(
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
    check(
        &source.replace("t.left, t.right", "t.right, t.left"),
        ExitValue::VerificationError,
        r"<stdin>(6,0): Error: a postcondition could not be proved on this return path
  |
6 | {}
  | ^

<stdin>(5,12): Related location: this is the postcondition that could not be proved
  |
5 |   ensures t == Fork(t.x, t.right, t.left)
  |             ^^


Dafny program verifier finished with 1 verified, 1 error
",
    );
}

#[test]
fn singleton_and_concatenation_need_the_original_fields() {
    let source = r"datatype Chain = End | Link(value: nat, tail: Chain)

function Join(xs: Chain, ys: Chain): Chain {
  if xs == End then ys else Link(xs.value, Join(xs.tail, ys))
}

function Flip(xs: Chain): Chain {
  if xs == End then End else Join(Flip(xs.tail), Link(xs.value, End))
}

lemma Rebuild(xs: Chain)
  requires xs != End
  ensures Join(Link(xs.value, End), xs.tail) == xs
{}

lemma Singleton(xs: Chain)
  requires xs != End && xs.tail == End
  ensures Flip(xs) == xs
{}
";
    check(
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 6 verified, 0 errors\n",
    );
    check(
        &source
            .replace(
                "Link(xs.value, End), xs.tail",
                "Link(xs.value + 1, End), xs.tail",
            )
            .replace("Flip(xs) == xs", "Flip(xs) == End"),
        ExitValue::VerificationError,
        r"<stdin>(14,0): Error: a postcondition could not be proved on this return path
   |
14 | {}
   | ^

<stdin>(13,49): Related location: this is the postcondition that could not be proved
   |
13 |   ensures Join(Link(xs.value + 1, End), xs.tail) == xs
   |                                                  ^^

<stdin>(19,0): Error: a postcondition could not be proved on this return path
   |
19 | {}
   | ^

<stdin>(18,19): Related location: this is the postcondition that could not be proved
   |
18 |   ensures Flip(xs) == End
   |                    ^^


Dafny program verifier finished with 4 verified, 2 errors
",
    );
}

const REVERSE: &str = r"function Back<T>(s: seq<T>): seq<T> {
  if s == [] then [] else Back(s[1..]) + [s[0]]
}

lemma Positions<T>(s: seq<T>)
  ensures |Back(s)| == |s|
  ensures forall i :: 0 <= i < |s| ==> Back(s)[i] == s[|s| - i - 1]
{}
";

#[test]
fn automatic_sequence_induction_proves_the_reverse_index() {
    check(
        REVERSE,
        ExitValue::Success,
        "\nDafny program verifier finished with 3 verified, 0 errors\n",
    );
    check(
        &REVERSE.replace("s[|s| - i - 1]", "s[i]"),
        ExitValue::VerificationError,
        r"<stdin>(8,0): Error: a postcondition could not be proved on this return path
  |
8 | {}
  | ^

<stdin>(7,10): Related location: this is the postcondition that could not be proved
  |
7 |   ensures forall i :: 0 <= i < |s| ==> Back(s)[i] == s[i]
  |           ^^^^^^


Dafny program verifier finished with 2 verified, 1 error
",
    );
}

#[test]
fn reversed_prefix_is_the_suffix() {
    let claim = r"
lemma PrefixBecomesSuffix()
  ensures Back([4]) == Back([4, 5])[1..]
{
  Positions([4]);
  Positions([4, 5]);
}
";
    check(
        &[REVERSE, claim].concat(),
        ExitValue::Success,
        "\nDafny program verifier finished with 5 verified, 0 errors\n",
    );
    check(
        &[REVERSE, &claim.replace("[1..]", "[..1]")].concat(),
        ExitValue::VerificationError,
        r"<stdin>(12,0): Error: a postcondition could not be proved on this return path
   |
12 | {
   | ^

<stdin>(11,20): Related location: this is the postcondition that could not be proved
   |
11 |   ensures Back([4]) == Back([4, 5])[..1]
   |                     ^^


Dafny program verifier finished with 4 verified, 1 error
",
    );
}

#[test]
fn enum_inequalities_split_all_remaining_constructors() {
    let source = r"datatype Tone = Copper | Jade | Amber

lemma Middle(t: Tone)
  requires t != Copper && t != Amber
  ensures t == Jade
{}
";
    check(
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 1 verified, 0 errors\n",
    );
    check(
        &source.replace(" && t != Amber", ""),
        ExitValue::VerificationError,
        r"<stdin>(6,0): Error: a postcondition could not be proved on this return path
  |
6 | {}
  | ^

<stdin>(5,12): Related location: this is the postcondition that could not be proved
  |
5 |   ensures t == Jade
  |             ^^


Dafny program verifier finished with 0 verified, 1 error
",
    );
}

#[test]
fn partial_destructors_report_every_valid_constructor() {
    let source = r"datatype Choice = Empty | One(n: int) | Two(n: int, k: int) | Three(n: int, k: int, j: int)
function Last(t: Choice): int
  requires t.Three?
{ t.j }
function Middle(t: Choice): int
  requires t.Two? || t.Three?
{ t.k }
function First(t: Choice): int
  requires t != Empty
{ t.n }
";
    check(
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 3 verified, 0 errors\n",
    );
    check(
        &source
            .lines()
            .filter(|line| !line.contains("requires"))
            .collect::<Vec<_>>()
            .join("\n"),
        ExitValue::VerificationError,
        r"<stdin>(3,4): Error: destructor 'j' can only be applied to datatype values constructed by 'Three'
  |
3 | { t.j }
  |     ^

<stdin>(5,4): Error: destructor 'k' can only be applied to datatype values constructed by 'Two' or 'Three'
  |
5 | { t.k }
  |     ^

<stdin>(7,4): Error: destructor 'n' can only be applied to datatype values constructed by 'One', 'Two', or 'Three'
  |
7 | { t.n }
  |     ^


Dafny program verifier finished with 0 verified, 3 errors
",
    );
}

/// A sequence in a generic domain contains only elements of T, and can
/// be nonempty only if T is inhabited. Both nested binders are local.
fn check_sequence_domain(
    seq: &bayleaf_boogie::BoogieExpr,
    tag: &bayleaf_boogie::BoogieExpr,
    elements: &bayleaf_boogie::BoogieExpr,
    inhabited: &bayleaf_boogie::BoogieExpr,
) {
    use bayleaf_boogie::{BBinOp, BoogieExpr as E, BoogieSort};

    let E::Quant { vars, .. } = elements else {
        panic!("missing element domain {elements:?}");
    };
    let [(index, BoogieSort::Int)] = vars.as_slice() else {
        panic!("expected one bound index {vars:?}");
    };
    let i = E::var(index);
    assert_ne!(&i, seq);
    let read = E::app("Seq#Index", vec![seq.clone(), i.clone()]);
    let len = E::app("Seq#Length", vec![seq.clone()]);
    let member = |item| E::app("$IsType", vec![item, tag.clone()]);
    let range = E::and(
        E::bin(BBinOp::Le, E::int(0), i.clone()),
        E::bin(BBinOp::Lt, i, len.clone()),
    );
    assert_eq!(
        *elements,
        E::forall(
            vars.clone(),
            vec![vec![read.clone()]],
            None,
            E::implies(range, member(read))
        )
    );

    let E::Binary(BBinOp::Implies, nonempty, witness) = inhabited else {
        panic!("missing nonempty condition {inhabited:?}");
    };
    assert_eq!(**nonempty, E::bin(BBinOp::Lt, E::int(0), len));
    let E::Quant {
        is_forall: false,
        vars,
        triggers,
        body,
        ..
    } = witness.as_ref()
    else {
        panic!("missing element witness {witness:?}");
    };
    let [(name, BoogieSort::Box)] = vars.as_slice() else {
        panic!("expected one bound element {vars:?}");
    };
    assert_eq!(triggers, &Vec::<Vec<E>>::new());
    assert_ne!(&E::var(name), seq);
    assert_eq!(**body, member(E::var(name)));
}

#[test]
fn sequence_hypotheses_use_rank_without_a_self_matching_length_trigger() {
    use bayleaf_boogie::{BBinOp, BoogieCmd, BoogieExpr, BoogieSort, translate_to_boogie};
    use bayleaf_core::{DafnyOptions, SourceMap};
    use bayleaf_resolve::resolve_units;
    use bayleaf_rewrite::rewrite_program;
    use bayleaf_syntax::load_program_with_includes;

    let opts = DafnyOptions::default();
    let mut sm = SourceMap::new();
    let parsed = load_program_with_includes(&mut sm, &[], Some(REVERSE.to_owned()), &opts);
    let resolved = resolve_units(&parsed.units, &opts).expect("resolve");
    let program = translate_to_boogie(&rewrite_program(&resolved, &opts), &opts);
    let mut forms = Vec::new();
    for (proc, cmd) in program
        .procs
        .iter()
        .flat_map(|p| p.body.iter().map(move |c| (p, c)))
    {
        let BoogieCmd::Assume(BoogieExpr::Quant {
            is_forall: true,
            vars,
            triggers,
            body,
            ..
        }) = cmd
        else {
            continue;
        };
        let [(name, BoogieSort::Seq)] = vars.as_slice() else {
            continue;
        };
        let [(input, BoogieSort::Seq)] = proc.params.as_slice() else {
            panic!("missing original sequence {:?}", proc.params);
        };
        assert_ne!(name, input);
        let [group] = triggers.as_slice() else {
            panic!("expected only the recursive call trigger, got {triggers:?}");
        };
        let bound = BoogieExpr::var(name);
        let [BoogieExpr::App(f, args)] = group.as_slice() else {
            panic!("expected one call {group:?}");
        };
        let [_, tag, arg] = args.as_slice() else {
            panic!("missing type argument {args:?}");
        };
        assert!(f.ends_with(".Back"));
        assert_eq!(arg, &bound);
        assert!(
            matches!(tag, BoogieExpr::App(f, ts) if f == "$UnknownType" && matches!(ts.as_slice(), [BoogieExpr::IntLit(_)]))
        );
        let BoogieExpr::Binary(BBinOp::Implies, domain, tail) = body.as_ref() else {
            panic!("missing generic sequence domain {body:?}");
        };
        // canCall distributes a conjunction into nested implications. The
        // actual induction hypothesis keeps the two domain facts together.
        let (elements, inhabited, hypothesis) =
            if let BoogieExpr::Binary(BBinOp::And, a, b) = domain.as_ref() {
                forms.push("hypothesis");
                (a, b, tail)
            } else {
                let BoogieExpr::Binary(BBinOp::Implies, b, hypothesis) = tail.as_ref() else {
                    panic!("missing canCall domain {tail:?}");
                };
                forms.push("canCall");
                (domain, b, hypothesis)
            };
        check_sequence_domain(&bound, tag, elements, inhabited);
        let BoogieExpr::Binary(BBinOp::Implies, guard, _) = hypothesis.as_ref() else {
            panic!("missing induction guard {body:?}");
        };
        let BoogieExpr::Binary(BBinOp::Lt, smaller, larger) = guard.as_ref() else {
            panic!("missing decrease {guard:?}");
        };
        assert_eq!(**smaller, BoogieExpr::app("Seq#Rank", vec![bound]));
        assert_eq!(
            **larger,
            BoogieExpr::app("Seq#Rank", vec![BoogieExpr::var(input)])
        );
    }
    assert_eq!(forms, ["canCall", "hypothesis"]);
}
