# Inspecting explicit CCG proofs

An explicit proof fixes the rules that are to combine a sequence of lexical
signs, and [`check`](../proof.qvr.md#reading-the-result) reports only the
sign it derives for the whole sequence. To see the category and
interpretation at intermediate steps, or to learn where a rejected proof
goes wrong, use the [proof inspector](../proof.qvr.md#inspecting-a-proof),
which returns the judgment $\delta \rhd [i, j) : X : m$ at every node of an
accepted proof and the first problem in a rejected one.

In the first test, a subject of category $NP$ precedes a verb of category
$S\backslash NP$. Backward application places the functor second in the
input, so the tree lists its argument before the functor even though the
interpretation $f\ a$ applies the functor to the argument. If this
derivation begins at the third token of a longer input, shifting the
locations by two preserves the addresses of both premises in the tree.

```qvr
import grammar.derivation as V
import grammar.sign as G
import categorial as C
import ccg.normal_form as N
import ccg.proof as P
import ccg.rules as R
import std.data as D
import std.syntax.lambda as L

define permit(step : N.History, primary : C.Category, secondary : C.Category) : D.Option[R.Crossing] !{} =
    return D.Some(R.Both)

define sign(c : C.Category, m : L.Lambda.Term) : G.Sign[C.Category] !{} =
    return G.Paired(c, m)

define signs(words : D.List[G.Sign[C.Category]]) : D.List[G.Sign[C.Category]] !{} =
    return words

define word_at(label : P.Judgment, position : Int) : V.Tree[P.Judgment] !{} =
    return V.Tip(label, V.AtToken(position))

define branch(label : P.Judgment, children : D.List[V.Tree[P.Judgment]]) : V.Tree[P.Judgment] !{} =
    return V.DerivationBranch(label, children)

define occurrence_at(label : P.Judgment, position : Int, address : D.List[Int]) : V.Occurrence[P.Judgment] !{} =
    return V.Occurs(label, V.AtToken(position), address)

define shifted(occurrence : V.Occurrence[P.Judgment]) : V.Location !{} =
    let V.Occurs(_, place, _) = occurrence
    case place
        V.AtToken(position) =>
            return V.AtToken(position + 2)
        _ =>
            return place

define relocated(result : P.Inspection) : D.List[V.Occurrence[P.Judgment]] !{} =
    case result
        P.Accepted(_, tree) =>
            let moved <- V.map_locations[P.Judgment](tree, shifted)
            V.leaves[P.Judgment](moved)
        P.Rejected(_) =>
            return D.Nil

test "backward application reports the sign and lists its premises in surface order" =
    let np = C.Atom("NP")
    let s = C.Atom("S")
    let a = L.Const("a", L.Base("e"))
    let f = L.Const("f", L.Unknown("p"))
    let subject = sign(np, a)
    let verb = sign(C.Under(s, np), f)
    let words = signs(D.Cons(subject, D.Cons(verb, D.Nil)))
    let step = N.B(C.Left, 0)
    let proof = P.Join(step, P.Word, P.Word)
    let conclusion = sign(s, L.App(f, a))
    let left_label = P.Judged(N.Lexical, subject)
    let right_label = P.Judged(N.Lexical, verb)
    let left = word_at(left_label, 0)
    let right = word_at(right_label, 1)
    let tree = branch(P.Judged(step, conclusion), D.Cons(left, D.Cons(right, D.Nil)))
    let actual = P.inspect(R.Innermost, N.All, permit, proof, words)
    let shifted_left = occurrence_at(left_label, 2, D.Cons(0, D.Nil))
    let shifted_right = occurrence_at(right_label, 3, D.Cons(1, D.Nil))
    expect actual == P.Accepted(conclusion, tree)
    expect P.check(R.Innermost, N.All, permit, proof, words) == D.Some(conclusion)
    expect relocated(actual) == D.Cons(shifted_left, D.Cons(shifted_right, D.Nil))
```

## Recording the coordinator

The two conjuncts below have the same lexical sign. Their token positions
still differ because the words occur on opposite sides of the coordinator.
The tree contains a leaf for the coordinator, whose meaning applies first
to the left conjunct and then to the right. Without a second sign for the
coordinator to occupy, inspection reports that the coordinator is missing at
position one.

```qvr
test "coordination distinguishes two occurrences of the same lexical sign" =
    let np = C.Atom("NP")
    let a = L.Const("a", L.Base("e"))
    let op = L.Const("and", L.Unknown("conj"))
    let conjunct = sign(np, a)
    let coordinator = sign(C.Atom("conj"), op)
    let words = signs(D.Cons(conjunct, D.Cons(coordinator, D.Cons(conjunct, D.Nil))))
    let label = P.Judged(N.Lexical, conjunct)
    let left = word_at(label, 0)
    let middle = word_at(P.Judged(N.Lexical, coordinator), 1)
    let right = word_at(label, 2)
    let conclusion = sign(np, L.App(L.App(op, a), a))
    let tree = branch(P.Judged(N.Coordinated, conclusion), D.Cons(left, D.Cons(middle, D.Cons(right, D.Nil))))
    let proof = P.Conjoin(P.Word, P.Word)
    expect P.inspect(R.Innermost, N.All, permit, proof, words) == P.Accepted(conclusion, tree)
    expect P.inspect(R.Innermost, N.All, permit, proof, D.Cons(conjunct, D.Nil)) == P.Rejected(P.MissingCoordinator(1))
```

## Locating the first failure

In the proof below, an initial mark could attach to a sentence, but the
specified forward application fails to derive that sentence from $NP$ and
$S\backslash NP$. Its span begins at position one, after the mark, and ends
at position three, just after the verb, so the report is
`RuleFailed(B(Right, 0), 1, 3)`. If we omit the verb, inspection reaches the
missing word before it can try the application. A proof that stops after the
mark instead leaves the remaining assignment unread.

```qvr
test "inspection locates a failing child before the enclosing rule" =
    let np = C.Atom("NP")
    let s = C.Atom("S")
    let mark = sign(C.Atom(","), L.Const(",", L.Unknown("punct")))
    let subject = sign(np, L.Const("a", L.Base("e")))
    let verb = sign(C.Under(s, np), L.Const("f", L.Unknown("p")))
    let words = signs(D.Cons(mark, D.Cons(subject, D.Cons(verb, D.Nil))))
    let shorter = signs(D.Cons(mark, D.Cons(subject, D.Nil)))
    let wrong = N.B(C.Right, 0)
    let bad_child = P.Join(wrong, P.Word, P.Word)
    let proof = P.Join(N.Punctuated(C.Left), P.Word, bad_child)
    expect P.inspect(R.Innermost, N.All, permit, proof, words) == P.Rejected(P.RuleFailed(wrong, 1, 3))
    expect P.inspect(R.Innermost, N.All, permit, proof, shorter) == P.Rejected(P.MissingWord(2))
    expect P.inspect(R.Innermost, N.All, permit, P.Word, words) == P.Rejected(P.UnusedWord(1))
    expect P.check(R.Innermost, N.All, permit, proof, words) == D.None
```

## Type changes

A conversion from $N$ to $NP$ yields a branch with one child and a `Changed`
judgment, whose interpretation applies the conversion's operator to that of
the noun. Changing the index to one absent from the inventory fails at the
current position, before the proof consumes the noun.

```qvr
test "a conversion contributes a unary judgment and must be in the inventory" =
    let n = C.Atom("N")
    let np = C.Atom("NP")
    let a = L.Const("a", L.Base("e"))
    let op = L.Const("nom", L.Unknown("nom"))
    let noun = sign(n, a)
    let words = signs(D.Cons(noun, D.Nil))
    let change = P.Convert(n, np, op)
    let child = word_at(P.Judged(N.Lexical, noun), 0)
    let conclusion = sign(np, L.App(op, a))
    let tree = branch(P.Judged(N.Changed, conclusion), D.Cons(child, D.Nil))
    let proof = P.Change(0, P.Word)
    expect P.inspect_with_changes(D.Cons(change, D.Nil), R.Innermost, N.All, permit, proof, words) == P.Accepted(conclusion, tree)
    expect P.inspect_with_changes(D.Cons(change, D.Nil), R.Innermost, N.All, permit, P.Change(1, P.Word), words) == P.Rejected(P.MissingConversion(1, 0))
```

The tree that inspection returns has the type shared by every grammar
formalism in
[`grammar.derivation`](https://github.com/quivers-dev/grammar/blob/main/grammar/derivation.qvr.md),
so its leaves can be listed, folded over, and aligned with an input by the
operations defined there. The [dependency analysis](../dependencies.qvr.md)
uses the same tree to locate the coordinators of a proof.
