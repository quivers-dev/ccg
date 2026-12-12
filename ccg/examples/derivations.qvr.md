# What does a proof establish?

Given a derivation and a lexical assignment, the [proof checker](../proof.qvr.md)
determines whether the rules apply to the premises as stated and what
category and interpretation they derive. It also checks that the derivation
consumes the entire assignment. In the [chart examples](extensions.qvr.md),
we fix the sequence of words and ask how many proofs the grammar licenses.

To examine the categories and interpretations of intermediate steps, use an
[annotated derivation](inspection.qvr.md).

## The local grammar

For this grammar we bound composition (B) at degree two and allow only
harmonic instances in the forward direction. Backward crossed composition is
possible if the two functors have the same target. The grammar also specifies
a single raising target for a subject, allows coordination of noun phrases,
and treats a comma as punctuation.

```qvr
import grammar.sign as G
import categorial as C
import ccg.rules as R
import ccg.normal_form as N
import ccg.proof as P
import ccg.semantics as S
import std.syntax.lambda as L
import std.data as D

# The restrictions in permit concern the categories of this particular
# grammar.
define permit(step : N.History, x : C.Category, y : C.Category) : D.Option[R.Crossing] !{} =
    case step
        N.B(C.Right, n) if n <= 2 =>
            return D.Some(R.HarmonicOnly)
        N.B(C.Left, n) if n <= 2 =>
            let tx <- R.target(x)
            let ty <- R.target(y)
            let same <- C.Category.eq(tx, ty)
            if same then
                return D.Some(R.Both)
            else
                return D.Some(R.HarmonicOnly)
        N.Substituted(_) =>
            return D.Some(R.Both)
        N.Distributed(_, _) =>
            return D.Some(R.Both)
        N.Raised(C.Right) =>
            let subject <- C.Category.eq(x, C.Atom("NP"))
            let raised <- C.Category.eq(y, C.Over(C.Atom("S"), C.Under(C.Atom("S"), C.Atom("NP"))))
            if subject && raised then
                return D.Some(R.Both)
            else
                return D.None
        N.Coordinated =>
            let np <- C.Category.eq(x, C.Atom("NP"))
            let conj <- C.Category.eq(y, C.Atom("and"))
            if np && conj then
                return D.Some(R.Both)
            else
                return D.None
        N.Punctuated(_) =>
            let punct <- C.Category.eq(y, C.Atom(","))
            if punct then
                return D.Some(R.Both)
            else
                return D.None
        _ =>
            return D.None

define sign(c : C.Category, m : L.Lambda.Term) : G.Sign[C.Category] !{} =
    return G.Paired(c, m)

define cons(a : G.Sign[C.Category], rest : D.List[G.Sign[C.Category]]) : D.List[G.Sign[C.Category]] !{} =
    return D.Cons(a, rest)
```

## Surface order and lexical coverage

If a subject precedes a verb of category `S\NP`, backward application takes
the verb as its functor. Reversing the words or omitting the verb should
thus block that derivation. A proof that leaves a word unused or treats a
lexical entry as a binary rule should also fail, independently of the order
of the words.

```qvr
test "binary direction and complete lexical coverage" =
    let s = C.Atom("S")
    let np = C.Atom("NP")
    let a = L.Const("a", L.Base("e"))
    let f = L.Const("f", L.Unknown("p"))
    let subject = sign(np, a)
    let verb = sign(C.Under(s, np), f)
    let words = cons(subject, cons(verb, D.Nil))
    let proof = P.Join(N.B(C.Left, 0), P.Word, P.Word)
    expect P.check(R.Innermost, N.All, permit, proof, words) == D.Some(sign(s, L.App(f, a)))
    expect P.check(R.Innermost, N.All, permit, P.Word, words) == D.None
    expect P.check(R.Innermost, N.All, permit, proof, cons(subject, D.Nil)) == D.None
    expect P.check(R.Innermost, N.All, permit, proof, cons(verb, cons(subject, D.Nil))) == D.None
    expect P.check(R.Innermost, N.All, permit, P.Join(N.Lexical, P.Word, P.Word), words) == D.None
```

## Distinguishing a lexical entry from a derived category

A lexical entry and an expression derived by raising can have the same
category and interpretation. The [history of the premise](../normal_form.qvr.md#tracking-degree-and-origin)
distinguishes them for purposes of constraint 5, which restricts the use of
the result of type raising. [Hockenmaier and Bisk (2010), §4.2](https://aclanthology.org/C10-1053/)

```qvr
test "the same raised shape can be lexical or derived" =
    let s = C.Atom("S")
    let np = C.Atom("NP")
    let a = L.Const("a", L.Base("e"))
    let f = L.Const("f", L.Unknown("p"))
    let verb = sign(C.Under(s, np), f)
    let words = cons(sign(np, a), cons(verb, D.Nil))
    let raised = P.Raise(C.Right, C.Plain, s, P.Word)
    let proof = P.Join(N.B(C.Right, 0), raised, P.Word)
    let ra = L.Lam(L.App(L.Lambda.Term.var(0), a))
    let lexical = sign(C.Over(s, C.Under(s, np)), ra)
    expect P.check(R.Innermost, N.All, permit, proof, words) == D.Some(sign(s, L.App(ra, f)))
    expect P.check(R.Innermost, N.BoundedRaising, permit, proof, words) == D.None
    expect P.check(R.Innermost, N.BoundedRaising, permit, P.Join(N.B(C.Right, 0), P.Word, P.Word), cons(lexical, cons(verb, D.Nil))) == D.Some(sign(s, L.App(ra, f)))
    expect P.check(R.Innermost, N.All, permit, P.Raise(C.Right, C.Plain, np, P.Word), cons(sign(np, a), D.Nil)) == D.None
```

## Restricting a rule instance

Since the grammar excludes crossed forward composition, the same premises can
combine under `Innermost` but fail to combine under `AnyOpposite`. Keeping
the direction fixed then allows us to isolate the effect of varying the
degree or the target of the secondary premise.

```qvr
test "a grammar can veto particular instances of composition" =
    let x = C.Atom("X")
    let y = C.Atom("Y")
    let z = C.Atom("Z")
    let f = L.Const("f", L.Unknown("f"))
    let g = L.Const("g", L.Unknown("g"))
    let functor = sign(C.Over(x, y), f)
    let yz = C.Over(y, z)
    let pair = cons(functor, cons(sign(C.Under(yz, x), g), D.Nil))
    let expected = L.Lam(L.Lam(L.App(f, L.App(L.App(g, L.Lambda.Term.var(1)), L.Lambda.Term.var(0)))))
    let b = P.Join(N.B(C.Right, 2), P.Word, P.Word)
    expect P.check(R.Innermost, N.All, permit, b, pair) == D.Some(sign(C.Under(C.Over(x, z), x), expected))
    expect P.check(R.AnyOpposite, N.All, permit, b, pair) == D.None
    expect P.check(R.Innermost, N.All, permit, P.Join(N.B(C.Right, 3), P.Word, P.Word), cons(functor, cons(sign(C.Over(C.Over(yz, x), x), g), D.Nil))) == D.None
    let backwards = P.Join(N.B(C.Left, 1), P.Word, P.Word)
    expect P.check(R.Innermost, N.All, permit, backwards, cons(sign(yz, g), cons(sign(C.Under(x, y), f), D.Nil))) == D.None
    expect P.check(R.Innermost, N.All, permit, backwards, cons(sign(yz, g), cons(sign(C.Under(y, y), f), D.Nil))) == D.Some(sign(yz, L.Lam(L.App(f, L.App(g, L.Lambda.Term.var(0))))))
```

## Comparing terms

In the interpretation of S, the same argument occurs twice. In D, the
corresponding variable occurs within a second abstraction. If a lexical term
contains a free variable at index zero, inserting that term under either
abstraction without shifting its indices would bind the variable.

The last D derivation introduces a further binder, with the two arguments of
`h` occurring in the order in which the result seeks them. Assigning degree
one to the same step leaves an intervening slash between `g` and its intended
argument.

```qvr
test "substitution and D have different argument structures" =
    let x = C.Atom("X")
    let y = C.Atom("Y")
    let z = C.Atom("Z")
    let w = C.Atom("W")
    let f = L.Const("f", L.Unknown("f"))
    let g = L.Const("g", L.Unknown("g"))
    let a = L.Lambda.Term.var(0)
    let b = L.Lambda.Term.var(1)
    let substitute = P.Join(N.Substituted(C.Left), P.Word, P.Word)
    let shared = cons(sign(C.Over(y, z), g), cons(sign(C.Over(C.Under(x, y), z), f), D.Nil))
    expect P.check(R.Innermost, N.All, permit, substitute, shared) == D.Some(sign(C.Over(x, z), L.Lam(L.App(L.App(f, a), L.App(g, a)))))
    let distribute = P.Join(N.Distributed(C.Right, 1), P.Word, P.Word)
    let nested = cons(sign(C.Over(x, C.Under(y, z)), f), cons(sign(C.Over(y, w), g), D.Nil))
    expect P.check(R.Innermost, N.All, permit, distribute, nested) == D.Some(sign(C.Over(x, C.Under(w, z)), L.Lam(L.App(f, L.Lam(L.App(g, L.App(b, a)))))))
    expect P.check(R.Innermost, N.All, permit, distribute, shared) == D.None
    let deeper = cons(sign(C.Over(x, C.Under(C.Over(y, x), z)), f), cons(sign(C.Over(y, w), g), D.Nil))
    let lift = P.Join(N.Distributed(C.Right, 2), P.Word, P.Word)
    let body = L.App(g, L.App(L.App(L.Lambda.Term.var(2), b), a))
    let out = C.Over(x, C.Under(C.Over(w, x), z))
    expect P.check(R.Innermost, N.All, permit, lift, deeper) == D.Some(sign(out, L.Lam(L.App(f, L.Lam(L.Lam(body))))))
    expect P.check(R.Innermost, N.All, permit, distribute, deeper) == D.None
    expect S.lifted_term(0, f, g) == D.None

test "new binders cannot capture free variables in a lexical term" =
    let a = L.Lambda.Term.var(0)
    let b = L.Lambda.Term.var(1)
    let c = L.Lambda.Term.var(2)
    expect S.compose_term(2, a, a) == D.Some(L.Lam(L.Lam(L.App(c, L.App(L.App(c, b), a)))))
    expect S.compose_term(-1, a, a) == D.None
    expect S.substitute_term(a, a) == L.Lam(L.App(L.App(b, a), L.App(b, a)))
    expect S.distribute_term(a, a) == L.Lam(L.App(b, L.Lam(L.App(c, L.App(b, a)))))
    expect S.raise_term(L.Lam(L.App(a, b))) == L.Lam(L.App(a, L.Lam(L.App(a, c))))
```

## Conjunction, punctuation and type changing

The coordinator applies to the meanings of two conjuncts of compatible
category, while punctuation leaves the interpretation of the expression it
attaches to unchanged. We compare the two orders of attachment in
[Hockenmaier and Bisk (2010), §4.2](https://aclanthology.org/C10-1053/). For
unary type change, a proof must refer to a conversion the grammar licenses
and cannot apply two conversions in succession.

```qvr
test "a coordinator contributes its meaning between matching conjuncts" =
    let np = C.Atom("NP")
    let a = L.Const("a", L.Base("e"))
    let b = L.Const("b", L.Base("e"))
    let op = L.Const("and", L.Unknown("and"))
    let conj = sign(C.Atom("and"), op)
    let words = cons(sign(np, a), cons(conj, cons(sign(np, b), D.Nil)))
    let proof = P.Conjoin(P.Word, P.Word)
    expect P.check(R.Innermost, N.All, permit, proof, words) == D.Some(sign(np, L.App(L.App(op, a), b)))
    expect P.check(R.Innermost, N.All, permit, proof, cons(sign(np, a), cons(conj, cons(sign(C.Atom("N"), b), D.Nil)))) == D.None
    expect P.check(R.Innermost, N.All, permit, proof, cons(sign(np, a), cons(sign(np, op), cons(sign(np, b), D.Nil)))) == D.None
    expect P.check(R.Innermost, N.BoundedRaising, permit, P.Raise(C.Right, C.Plain, C.Atom("S"), proof), words) == D.None

test "punctuation keeps the content meaning and has a canonical attachment order" =
    let a = L.Const("a", L.Base("e"))
    let noun = sign(C.Atom("NP"), a)
    let comma = sign(C.Atom(","), L.Const("null", L.Unknown("_")))
    let words = cons(comma, cons(noun, cons(comma, D.Nil)))
    let initial = N.Punctuated(C.Left)
    let final = N.Punctuated(C.Right)
    let first = P.Join(final, P.Join(initial, P.Word, P.Word), P.Word)
    let second = P.Join(initial, P.Word, P.Join(final, P.Word, P.Word))
    expect P.check(R.Innermost, N.All, permit, first, words) == D.Some(noun)
    expect P.check(R.Innermost, N.BoundedRaising, permit, first, words) == D.None
    expect P.check(R.Innermost, N.BoundedRaising, permit, second, words) == D.Some(noun)
    expect P.check(R.Innermost, N.All, permit, P.Join(initial, P.Word, P.Word), cons(noun, cons(noun, D.Nil))) == D.None

test "a type change must license both the category and the interpretation" =
    let n = C.Atom("N")
    let np = C.Atom("NP")
    let a = L.Const("a", L.Base("e"))
    let op = L.Const("det", L.Unknown("det"))
    let word = cons(sign(n, a), D.Nil)
    let proof = P.Change(0, P.Word)
    let rule = P.Convert(n, np, op)
    expect P.check_with_changes(D.Cons(rule, D.Nil), R.Innermost, N.All, permit, proof, word) == D.Some(sign(np, L.App(op, a)))
    expect P.check_with_changes(D.Cons(rule, D.Nil), R.Innermost, N.All, permit, proof, cons(sign(np, a), D.Nil)) == D.None
    expect P.check_with_changes(D.Cons(rule, D.Nil), R.Innermost, N.All, permit, P.Change(1, P.Word), word) == D.None
    expect P.check_with_changes(D.Cons(rule, D.Cons(P.Convert(np, n, op), D.Nil)), R.Innermost, N.All, permit, P.Change(1, proof), word) == D.None
    expect P.check(R.Innermost, N.All, permit, proof, word) == D.None
```

## Restricting the secondary premise

[Kuhlmann, Koller and Satta (2010), §2.5, Figure
2](https://aclanthology.org/P10-1055/) consider a grammar intended to
generate equal numbers of *a*s, *b*s, and *c*s in successive blocks. At *n* =
2, the unrestricted grammar derives both `aabbcc` and `ababcc`. Requiring a
secondary premise of the form `(b/c)\a` or `((b/c)/b)\a` preserves the
derivation of `aabbcc` given here and blocks the corresponding derivation of
`ababcc`.

The comparison concerns these two proofs. A proof that the restricted
grammar generates the intended language would require a separate argument
about the set of strings it derives.

```qvr
# At n = 2, hold the lexical assignments in Kuhlmann, Koller and Satta
# (2010), Fig. 2, fixed and vary the restriction on the secondary premise.
define pure(step : N.History, x : C.Category, y : C.Category) : D.Option[R.Crossing] !{} =
    case step
        N.B(_, n) if n <= 3 =>
            return D.Some(R.Both)
        _ =>
            return D.None

define restricted(step : N.History, x : C.Category, y : C.Category) : D.Option[R.Crossing] !{} =
    case step
        N.B(_, n) if n > 0 =>
            let b = C.Atom("b")
            let bc = C.Over(b, C.Atom("c"))
            let a = C.Atom("a")
            let smaller <- C.Category.eq(y, C.Under(bc, a))
            let larger <- C.Category.eq(y, C.Under(C.Over(bc, b), a))
            if smaller || larger then
                pure(step, x, y)
            else
                return D.None
        _ =>
            pure(step, x, y)

define root_of(allow : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : P.Proof, words : D.List[G.Sign[C.Category]]) : D.Option[C.Category] !{} =
    let result <- P.check(R.Innermost, N.All, allow, proof, words)
    case result
        D.Some(G.Paired(c, _)) =>
            return D.Some(c)
        D.None =>
            return D.None

test "a restriction on the secondary premise separates aabbcc and ababcc" =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let c = C.Atom("c")
    let s = C.Atom("s")
    let m = L.Const("m", L.Unknown("m"))
    let first = sign(a, m)
    let middle = sign(C.Under(C.Over(C.Over(s, c), b), a), m)
    let last = sign(C.Under(C.Over(b, c), a), m)
    let suffix = cons(last, cons(sign(c, m), cons(sign(c, m), D.Nil)))
    let grouped = cons(first, cons(first, cons(middle, suffix)))
    let interleaved = cons(first, cons(middle, cons(first, suffix)))
    let f = N.B(C.Right, 0)
    let r = N.B(C.Left, 0)
    let pair = P.Join(r, P.Word, P.Word)
    let aabb = P.Join(r, P.Word, P.Join(N.B(C.Right, 2), pair, P.Word))
    let abab = P.Join(N.B(C.Right, 1), pair, pair)
    let p = P.Join(f, P.Join(f, aabb, P.Word), P.Word)
    let q = P.Join(f, P.Join(f, abab, P.Word), P.Word)
    expect root_of(pure, p, grouped) == D.Some(s)
    expect root_of(restricted, p, grouped) == D.Some(s)
    expect root_of(pure, q, interleaved) == D.Some(s)
    expect root_of(restricted, q, interleaved) == D.None
```
