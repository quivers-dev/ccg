# Checking a derivation

Given a derivation, which assignments of categories to the words license it,
and what interpretation does each assignment yield? For a `Word` in the
proof, the checker reads the next pair of a category and a lambda term from
the lexical assignment. Changing the category assigned to a single word can
thus prevent a rule in the proof from applying. The [derivation tests](examples/derivations.qvr.md)
also hold the lexical assignment fixed and vary the rules.

```qvr
# Each leaf consumes one lexical sign. The rule at each internal node
# determines how to combine the categories and interpretations of its
# children.
import grammar.sign as G
import grammar.derivation as V
import categorial as C
import ccg.rules as R
import ccg.semantics as S
import ccg.normal_form as N
import std.data as D
import std.syntax.lambda as L

export family Proof : Type
    constructor Word : Proof
    constructor Join : N.History * Proof * Proof -> Proof
    constructor Raise : C.Direction * C.Mode * C.Category * Proof -> Proof
    constructor Conjoin : Proof * Proof -> Proof
    constructor Change : Int * Proof -> Proof

#! A conversion specifies a source category, a target category, and an
#! operator on meanings. Its position in the grammar's list identifies it in
#! a proof.
export family Conversion : Type
    constructor Convert : C.Category * C.Category * L.Lambda.Term -> Conversion

family Item : Type
    constructor ItemAt : C.Category * L.Lambda.Term * N.History -> Item

#! A proof step and the sign derived at that step.
export family Judgment : Type
    constructor Judged : N.History * G.Sign[C.Category] -> Judgment

export family Problem : Type deriving (Eq, Show)
    constructor MissingWord : Int -> Problem
    constructor MissingCoordinator : Int -> Problem
    constructor MissingConversion : Int * Int -> Problem
    constructor RuleFailed : N.History * Int * Int -> Problem
    constructor UnusedWord : Int -> Problem

export family Inspection : Type
    constructor Accepted : G.Sign[C.Category] * V.Tree[Judgment] -> Inspection
    constructor Rejected : Problem -> Inspection

family Settings : Type
    constructor Config : D.List[Conversion] * R.Spine * N.Policy * (N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}) -> Settings

family Result[A : Type] : Type
    constructor Done : Item * A * D.List[G.Sign[C.Category]] * Int -> Result[A]
    constructor Fail : Problem -> Result[A]
```

## Licensing a binary step

In a backward combination, the primary functor occurs to the right of its
argument. To state restrictions on the primary functor independently of where
it occurs, we pass its category first to the grammar's permission function.
In the [local grammar](examples/derivations.qvr.md#the-local-grammar), for
instance, the permission function allows backward crossed composition if
the targets of the two premises agree.

The permission function can inspect the categories and rule, and the
[normal-form policy](normal_form.qvr.md) can further distinguish two
premises of the same category by how they were derived. If both checks pass,
the checker uses the [category operations](rules.qvr.md) and the
[rules on terms](semantics.qvr.md#applying-a-rule-directly-to-terms) to derive
the conclusion.

With punctuation, the function receives the category of the expression to
which the mark attaches, followed by the category of the mark itself. The
direction specifies which side of the expression the mark occurs on.

```qvr
# The direction of a binary rule tells us which premise to pass first.
define forwards(step : N.History) : D.Option[C.Direction] !{} =
    case step
        N.B(d, _) =>
            return D.Some(d)
        N.Substituted(d) =>
            return D.Some(d)
        N.Distributed(d, _) =>
            return D.Some(d)
        N.Punctuated(d) =>
            return D.Some(d)
        _ =>
            return D.None

define combine(spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, step : N.History, primary : Item, secondary : Item) : D.Option[Item] !{} =
    let ItemAt(a, f, h) = primary
    let ItemAt(b, g, k) = secondary
    let admitted <- permit(step, a, b)
    let ok <- N.allows(policy, step, h, k)
    case admitted
        D.Some(choice) if ok =>
            case step
                N.B(d, n) =>
                    let result <- R.compose(d, n, spine, choice, a, b)
                    case result
                        D.Some(x) =>
                            let meaning <- S.compose_term(n, f, g)
                            case meaning
                                D.Some(t) =>
                                    return D.Some(ItemAt(x, t, step))
                                D.None =>
                                    return D.None
                        D.None =>
                            return D.None
                N.Substituted(d) =>
                    let result <- R.substitute(d, choice, a, b)
                    case result
                        D.Some(x) =>
                            let meaning <- S.substitute_term(f, g)
                            return D.Some(ItemAt(x, meaning, step))
                        D.None =>
                            return D.None
                N.Distributed(d, n) =>
                    let result <- R.lifted(d, n, a, b)
                    case result
                        D.Some(x) =>
                            let meaning <- S.lifted_term(n, f, g)
                            case meaning
                                D.Some(t) =>
                                    return D.Some(ItemAt(x, t, step))
                                D.None =>
                                    return D.None
                        D.None =>
                            return D.None
                N.Punctuated(_) =>
                    return D.Some(ItemAt(a, f, step))
                _ =>
                    return D.None
        _ =>
            return D.None

define combine_in_order(spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, step : N.History, left : Item, right : Item) : D.Option[Item] !{} =
    let side <- forwards(step)
    case side
        D.Some(C.Right) =>
            combine(spine, policy, permit, step, left, right)
        D.Some(C.Left) =>
            combine(spine, policy, permit, step, right, left)
        D.None =>
            return D.None
```

## Consuming the lexical assignment

Checking a subtree returns its conclusion and the part of the lexical
assignment it did not consume. For conjunction, this remainder begins with
the coordinator after we check the left conjunct. Once the
categories of the two conjuncts unify, the permission function checks whether
the coordinator can conjoin expressions of the resulting category. The
coordinator then applies to their meanings in left-to-right order.

We adopt a restricted version of the unary type change rule in [Hockenmaier
and Bisk (2010)](https://aclanthology.org/C10-1053/) (p. 467). The grammar
lists a finite set of conversions, each specifying how the category and
interpretation change, and disallows two consecutive conversions.

```qvr
define replay[A : Type](settings : Settings, tip : Item * Int -> A !{}, branch : Item * D.List[A] -> A !{}, proof : Proof, words : D.List[G.Sign[C.Category]], start : Int) : Result[A] !{} =
    let Config(changes, spine, policy, permit) = settings
    case proof
        Word =>
            case words
                D.Cons(G.Paired(c, m), rest) =>
                    let item = ItemAt(c, m, N.Lexical)
                    let value <- tip(item, start)
                    return Done(item, value, rest, start + 1)
                D.Nil =>
                    return Fail(MissingWord(start))
        Join(step, left, right) =>
            let first <- replay[A](settings, tip, branch, left, words, start)
            case first
                Fail(problem) =>
                    return Fail(problem)
                Done(a, left_value, remaining, middle) =>
                    let second <- replay[A](settings, tip, branch, right, remaining, middle)
                    case second
                        Fail(problem) =>
                            return Fail(problem)
                        Done(b, right_value, rest, end) =>
                            let combined <- combine_in_order(spine, policy, permit, step, a, b)
                            case combined
                                D.Some(item) =>
                                    let value <- branch(item, D.Cons(left_value, D.Cons(right_value, D.Nil)))
                                    return Done(item, value, rest, end)
                                D.None =>
                                    return Fail(RuleFailed(step, start, end))
        Change(index, child) =>
            let conversion <- D.nth[Conversion](changes, index)
            case conversion
                D.Some(Convert(source, target, op)) =>
                    let premise <- replay[A](settings, tip, branch, child, words, start)
                    case premise
                        Done(ItemAt(c, m, h), child_value, rest, end) =>
                            let compatible <- C.matches(c, source)
                            let previous <- N.History.eq(h, N.Changed)
                            if compatible && not previous then
                                let item = ItemAt(target, L.App(op, m), N.Changed)
                                let value <- branch(item, D.Cons(child_value, D.Nil))
                                return Done(item, value, rest, end)
                            else
                                return Fail(RuleFailed(N.Changed, start, end))
                        Fail(problem) =>
                            return Fail(problem)
                D.None =>
                    return Fail(MissingConversion(index, start))
        Raise(d, mode, t, child) =>
            let premise <- replay[A](settings, tip, branch, child, words, start)
            case premise
                Done(ItemAt(x, m, h), child_value, rest, end) =>
                    let step = N.Raised(d)
                    let ok <- N.allows(policy, step, h, N.Lexical)
                    let raised <- R.raise_to(d, mode, x, t)
                    case raised
                        D.Some(out) if ok =>
                            let admitted <- permit(step, x, out)
                            case admitted
                                D.Some(_) =>
                                    let term <- S.raise_term(m)
                                    let item = ItemAt(out, term, step)
                                    let value <- branch(item, D.Cons(child_value, D.Nil))
                                    return Done(item, value, rest, end)
                                D.None =>
                                    return Fail(RuleFailed(step, start, end))
                        _ =>
                            return Fail(RuleFailed(step, start, end))
                Fail(problem) =>
                    return Fail(problem)
        Conjoin(left, right) =>
            let first <- replay[A](settings, tip, branch, left, words, start)
            case first
                Done(ItemAt(x, f, _), left_value, D.Cons(G.Paired(conj, op), remaining), middle) =>
                    let second <- replay[A](settings, tip, branch, right, remaining, middle + 1)
                    case second
                        Done(ItemAt(y, g, _), right_value, rest, end) =>
                            let agreement <- C.unify(x, y)
                            case agreement
                                D.Some(shared) =>
                                    let admitted <- permit(N.Coordinated, shared, conj)
                                    case admitted
                                        D.Some(_) =>
                                            let item = ItemAt(shared, L.App(L.App(op, f), g), N.Coordinated)
                                            let coordinator <- tip(ItemAt(conj, op, N.Lexical), middle)
                                            let value <- branch(item, D.Cons(left_value, D.Cons(coordinator, D.Cons(right_value, D.Nil))))
                                            return Done(item, value, rest, end)
                                        D.None =>
                                            return Fail(RuleFailed(N.Coordinated, start, end))
                                D.None =>
                                    return Fail(RuleFailed(N.Coordinated, start, end))
                        Fail(problem) =>
                            return Fail(problem)
                Done(_, _, D.Nil, middle) =>
                    return Fail(MissingCoordinator(middle))
                Fail(problem) =>
                    return Fail(problem)
```

## Reading the result

The checker requires the proof to consume the entire assignment. A proof of
a noun phrase can satisfy this condition, so use `grammar.sign.category` if
you also want to verify that the conclusion is a sentence. To compare
interpretations up to normalization, use `grammar.sign.normal_meaning`.

If the grammar allows unary type changes, pass the list of conversions to
`check_with_changes`. Calling `check` amounts to taking this list to be
empty.

```qvr
define omit_tip(item : Item, position : Int) : Bool !{} =
    return false

define omit_branch(item : Item, children : D.List[Bool]) : Bool !{} =
    return false

#! Check the proof against the lexical signs in their order of occurrence.
#! The permission function can reject a step by returning None. Its two
#! arguments after the rule are the primary and secondary categories for a
#! binary combination, the source and result for raising, and the shared
#! category and the coordinator's category for conjunction.
export define check(spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : Proof, words : D.List[G.Sign[C.Category]]) : D.Option[G.Sign[C.Category]] !{} =
    check_with_changes(D.Nil, spine, policy, permit, proof, words)

#! Allow a single conversion from X : m to Y : op(m) at a time. Each
#! conversion must occur in the grammar's finite list.
export define check_with_changes(changes : D.List[Conversion], spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : Proof, words : D.List[G.Sign[C.Category]]) : D.Option[G.Sign[C.Category]] !{} =
    let result <- replay[Bool](Config(changes, spine, policy, permit), omit_tip, omit_branch, proof, words, 0)
    case result
        Done(ItemAt(c, m, _), _, D.Nil, _) =>
            return D.Some(G.Paired(c, m))
        _ =>
            return D.None
```

## Inspecting a proof

To see how a proof derives its conclusion, use `inspect` or pass a list of
conversions to `inspect_with_changes`. These operations use the same rules as
`check` and record the rule and resulting sign at each node. The children
are in surface order, so the primary functor of a backward rule follows its
argument. A conjunction has three children, including a lexical leaf for
the coordinator. Leaf positions count from zero in the supplied assignment.
When the assignment corresponds to part of a larger input, use
`grammar.derivation.map_locations` to change the alignment.

On failure, inspection reports the first problem encountered during replay.
Binary rules check the left premise before the right and check the inference
once both are available. A `RuleFailed` records the rule and the half-open
interval spanned by its premises. A missing conversion is
reported when looking up its index, before checking its child. If the proof
succeeds but leaves words unread, `UnusedWord` gives the position of the
first one. The [inspection examples](examples/inspection.qvr.md) contrast
these outcomes.

```qvr
define judgment(item : Item) : Judgment !{} =
    let ItemAt(c, m, step) = item
    return Judged(step, G.Paired(c, m))

define record_word(item : Item, position : Int) : V.Tree[Judgment] !{} =
    let label <- judgment(item)
    return V.Tip(label, V.AtToken(position))

define record_step(item : Item, children : D.List[V.Tree[Judgment]]) : V.Tree[Judgment] !{} =
    let label <- judgment(item)
    return V.DerivationBranch(label, children)

export define inspect_with_changes(changes : D.List[Conversion], spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : Proof, words : D.List[G.Sign[C.Category]]) : Inspection !{} =
    let result <- replay[V.Tree[Judgment]](Config(changes, spine, policy, permit), record_word, record_step, proof, words, 0)
    case result
        Done(ItemAt(c, m, _), tree, D.Nil, _) =>
            return Accepted(G.Paired(c, m), tree)
        Done(_, _, D.Cons(_, _), end) =>
            return Rejected(UnusedWord(end))
        Fail(problem) =>
            return Rejected(problem)

export define inspect(spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : Proof, words : D.List[G.Sign[C.Category]]) : Inspection !{} =
    inspect_with_changes(D.Nil, spine, policy, permit, proof, words)
```
