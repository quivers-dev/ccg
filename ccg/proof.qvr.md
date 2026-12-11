# Checking a derivation

Suppose we fix the order in which the rules apply in a derivation. Which
assignments of categories to the words license that derivation, and what
interpretation does each yield?

A lexical assignment pairs the category of each word with a lambda term. Each
time we encounter `Word` in checking a proof, we take the next pair in the
lexical assignment. Changing the category we assign to a single word can thus
make a proof fail even if we leave every rule application in place. In the
[derivation tests](examples/derivations.qvr.md), we also hold the lexical
assignment fixed and vary the rules.

```qvr
# Each leaf consumes one lexical sign. The rule at each internal node
# determines how to combine the categories and interpretations of its
# children.
import grammar.sign as G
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

family Result : Type
    constructor Done : Item * D.List[G.Sign[C.Category]] -> Result
    constructor Fail : Result
```

## Licensing a binary step

In a backward combination, the primary functor occurs to the right of its
argument. To state restrictions on the primary functor independently of where
it occurs, we pass its category first to the grammar's permission function.
This function can, for instance, restrict the degree of composition, require
a particular target, or admit only harmonic instances of B or S.

A step must satisfy both these restrictions and the [normal-form
policy](normal_form.qvr.md), which can distinguish two constituents of the
same category by how they were derived.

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

define combine(spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, step : N.History, primary : Item, secondary : Item, rest : D.List[G.Sign[C.Category]]) : Result !{} =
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
                                    return Done(ItemAt(x, t, step), rest)
                                D.None =>
                                    return Fail
                        D.None =>
                            return Fail
                N.Substituted(d) =>
                    let result <- R.substitute(d, choice, a, b)
                    case result
                        D.Some(x) =>
                            let meaning <- S.substitute_term(f, g)
                            return Done(ItemAt(x, meaning, step), rest)
                        D.None =>
                            return Fail
                N.Distributed(d, n) =>
                    let result <- R.lifted(d, n, a, b)
                    case result
                        D.Some(x) =>
                            let meaning <- S.lifted_term(n, f, g)
                            case meaning
                                D.Some(t) =>
                                    return Done(ItemAt(x, t, step), rest)
                                D.None =>
                                    return Fail
                        D.None =>
                            return Fail
                N.Punctuated(_) =>
                    return Done(ItemAt(a, f, step), rest)
                _ =>
                    return Fail
        _ =>
            return Fail
```

## Consuming the lexical assignment

In addition to its conclusion, each subtree returns the portion of the
lexical assignment that remains to be read. For conjunction, the first word
left over after checking the left conjunct is the coordinator. Once the
categories of the two conjuncts unify, the permission function checks whether
the coordinator can conjoin expressions of the resulting category. The
coordinator then applies to their meanings in left-to-right order.

We adopt a restricted version of the unary type change rule in [Hockenmaier
and Bisk (2010)](https://aclanthology.org/C10-1053/) (p. 467). The grammar
lists a finite set of conversions, each specifying how the category and
interpretation change, and disallows two consecutive conversions.

```qvr
define replay(changes : D.List[Conversion], spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : Proof, words : D.List[G.Sign[C.Category]]) : Result !{} =
    case proof
        Word =>
            case words
                D.Cons(G.Paired(c, m), rest) =>
                    return Done(ItemAt(c, m, N.Lexical), rest)
                D.Nil =>
                    return Fail
        Join(step, left, right) =>
            let first <- replay(changes, spine, policy, permit, left, words)
            case first
                Fail =>
                    return Fail
                Done(a, remaining) =>
                    let second <- replay(changes, spine, policy, permit, right, remaining)
                    let side <- forwards(step)
                    case (side, second)
                        (D.Some(C.Right), Done(b, rest)) =>
                            let result <- combine(spine, policy, permit, step, a, b, rest)
                            return result
                        (D.Some(C.Left), Done(b, rest)) =>
                            let result <- combine(spine, policy, permit, step, b, a, rest)
                            return result
                        _ =>
                            return Fail
        Change(index, child) =>
            let conversion <- D.nth[Conversion](changes, index)
            case conversion
                D.Some(Convert(source, target, op)) =>
                    let premise <- replay(changes, spine, policy, permit, child, words)
                    case premise
                        Done(ItemAt(c, m, h), rest) =>
                            let compatible <- C.matches(c, source)
                            let previous <- N.History.eq(h, N.Changed)
                            if compatible && not previous then
                                return Done(ItemAt(target, L.App(op, m), N.Changed), rest)
                            else
                                return Fail
                        Fail =>
                            return Fail
                D.None =>
                    return Fail
        Raise(d, mode, t, child) =>
            let premise <- replay(changes, spine, policy, permit, child, words)
            case premise
                Done(ItemAt(x, m, h), rest) =>
                    let step = N.Raised(d)
                    let ok <- N.allows(policy, step, h, N.Lexical)
                    let raised <- R.raise_to(d, mode, x, t)
                    case raised
                        D.Some(out) if ok =>
                            let admitted <- permit(step, x, out)
                            case admitted
                                D.Some(_) =>
                                    let term <- S.raise_term(m)
                                    return Done(ItemAt(out, term, step), rest)
                                D.None =>
                                    return Fail
                        _ =>
                            return Fail
                Fail =>
                    return Fail
        Conjoin(left, right) =>
            let first <- replay(changes, spine, policy, permit, left, words)
            case first
                Done(ItemAt(x, f, _), D.Cons(G.Paired(conj, op), remaining)) =>
                    let second <- replay(changes, spine, policy, permit, right, remaining)
                    case second
                        Done(ItemAt(y, g, _), rest) =>
                            let agreement <- C.unify(x, y)
                            case agreement
                                D.Some(shared) =>
                                    let admitted <- permit(N.Coordinated, shared, conj)
                                    case admitted
                                        D.Some(_) =>
                                            return Done(ItemAt(shared, L.App(L.App(op, f), g), N.Coordinated), rest)
                                        D.None =>
                                            return Fail
                                D.None =>
                                    return Fail
                        Fail =>
                            return Fail
                _ =>
                    return Fail
```

## Reading the result

The checker accepts a proof only if it consumes the entire assignment. Since
a proof of a noun phrase can meet this condition just as well as a proof of a
sentence, use `grammar.sign.category` to check for a particular conclusion.
To compare interpretations up to normalization, use
`grammar.sign.normal_meaning`.

If the grammar allows unary type changes, pass the list of conversions to
`check_with_changes`. Calling `check` amounts to taking this list to be
empty.

```qvr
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
    let result <- replay(changes, spine, policy, permit, proof, words)
    case result
        Done(ItemAt(c, m, _), D.Nil) =>
            return D.Some(G.Paired(c, m))
        _ =>
            return D.None
```
