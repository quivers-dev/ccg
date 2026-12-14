# Multiset-CCG

In a language with [scrambling](https://en.wikipedia.org/wiki/Scrambling_(linguistics)),
the arguments of a verb can occur in several orders without a change in who
did what to whom. Turkish *Ayşe kitabı okuyor* (Ayşe book-ACC read-PROG) and
*kitabı Ayşe okuyor* both mean that Ayşe is reading the book. A category
such as $(S\backslash NP_{nom})\backslash NP_{acc}$ fixes the order in which
a functor combines with its arguments, and so a grammar with directional
slashes needs a separate lexical category, or a derivation with raising and
composition, for each order. If a transitive verb can combine with its
subject and object in either order, how do we determine which noun phrase
fills which role?

[Hoffman (1995, §3, (6)–(8))](https://doi.org/10.3115/976973.977008) answers
by letting a functor seek a
[multiset](https://en.wikipedia.org/wiki/Multiset) of arguments, any of
which it may combine with next. Case distinguishes the arguments even when
each can occur on either side of the verb. This module provides the
resulting formalism, Multiset-CCG, in two forms: (i) chart signatures over
categories that carry a list of argument positions; and (ii) operations on
single constituents that also compute interpretations and, following the
second half of Hoffman's proposal, pair each constituent with a category
that governs its information structure.

## Categories and rules

A category of Multiset-CCG has the form $X \lbrace Y_1, \ldots, Y_k \rbrace$,
where $X$ is the result and each $Y_j$ is an argument that may additionally
be marked as required on the left or on the right. A transitive verb whose
arguments are free in order is thus
$S \lbrace NP_{nom}, NP_{acc} \rbrace$. Writing $\uplus$ for multiset union,
application discharges any one member of the multiset, and composition
additionally passes on the arguments that the secondary functor still
lacks:

$$\frac{X(\Gamma \uplus \lbrace Y \rbrace) \qquad Y}{X \Gamma} \qquad\qquad \frac{X(\Gamma \uplus \lbrace Y \rbrace) \qquad Y \Delta}{X(\Gamma \uplus \Delta)}$$

Each rule has a forward form, shown here, in which the primary precedes the
secondary and $Y$ is not restricted to the left, and a backward form with
the order of the premises reversed, in which $Y$ is not restricted to the
right.

In a signature, each `Bag` adds an argument position to the functor, so the
verb above is `Bag(Bag(S, EitherSide(Nom)), EitherSide(Acc))`. A lexical
entry can restrict a position with `OnLeft` or `OnRight`, or it can leave
the direction unspecified with `EitherSide`. Since a chart rule must name
the position it discharges, the schema takes two indices: $n$ counts the
positions above the one discharged, and $m$ counts the open positions
transferred from the secondary functor. In both `Application` and
`Composition`, $n$ ranges up to two, and composition allows $m$ up to three.
To change either bound, instantiate the two rules of `Schema` directly.
[The two sample grammars](examples/word_order.qvr.md) hold the lexical
assignments fixed to test which dependencies require composition.

```qvr
# The position of an argument in the list identifies its semantic role
# independently of where it occurs in the string. Two positions can thus
# require the same category.
import categorial as C
import ccg.semantics as S
import grammar.sign as G
import grammar as Base
import std.syntax.lambda as L
import std.data as D

export index Orientation = EitherSide | OnLeft | OnRight

#! Bag(A, p(Y)) adds one occurrence of Y to A. The indices n and m count the
#! positions above this occurrence and the open positions transferred from
#! the secondary functor, respectively. Instantiate these schemata directly
#! to change either bound.
export deduction signature Schema
    extends Base.Chart
    atoms Bag, EitherSide, OnLeft, OnRight
    rule forward_slot[n : Nat, m : Nat, p : Orientation] : span(I, K, Bag(X, p(Y)) |Bag U ... n), span(K, J, Y |Bag V ... m) |- span(I, J, (X |Bag V ... m) |Bag U ... n)
    rule backward_slot[n : Nat, m : Nat, p : Orientation] : span(I, K, Y |Bag V ... m), span(K, J, Bag(X, p(Y)) |Bag U ... n) |- span(I, J, (X |Bag V ... m) |Bag U ... n)

export deduction signature Application
    extends Schema
    rules forward_slot[n <= 2, m == 0, p in {EitherSide, OnRight}], backward_slot[n <= 2, m == 0, p in {EitherSide, OnLeft}]

export deduction signature Composition
    extends Schema
    rules forward_slot[n <= 2, m <= 3, p in {EitherSide, OnRight}], backward_slot[n <= 2, m <= 3, p in {EitherSide, OnLeft}]
```

## Which argument fills which role?

The two arguments of a verb can belong to the same category without filling
the same semantic role, and a set of categories would conflate them. We thus represent the multiset as a list of
*slots*, so that an occurrence of a category is identified by its index, and
a proof specifies which compatible slot an expression fills even if the
category and permitted direction are the same for both. The index also
fixes the correspondence with the interpretation: the slot at index $j$ is
the $j$th argument that the functor's meaning receives. The
[scrambling examples](examples/scrambling.qvr.md#multiplicity) fill two
indistinguishable slots in both orders and obtain two interpretations.

A function may return another function that still requires arguments. In
this case the arguments of the latter become available only once those of
the former have been discharged. A `Valence` is accordingly either a
complete category or a group of slots around an inner valence,

$$V ::= X \mid V \Gamma,$$

and only the outermost nonempty group is available. This is the effect of
the nested argument groups that constrain extraction in
[Hoffman (1995, §5.3, Figure 3)](https://doi.org/10.3115/976973.977008).

```qvr
export family Slot : Type
    constructor Need : D.Option[C.Direction] * C.Category -> Slot

#! All arguments in the enclosing group must be discharged before a position
#! in this group becomes available.
export family Valence : Type
    constructor Complete : C.Category -> Valence
    constructor Group : Valence * D.List[Slot] -> Valence

export family Predicate : Type
    constructor Frame : Valence * L.Lambda.Term -> Predicate

#! Remove each empty multiset of arguments, including any empty group that
#! becomes accessible in the process.
export define group(inner : Valence, slots : D.List[Slot]) : Valence !{} =
    case slots
        D.Nil =>
            case inner
                Group(next, xs) =>
                    group(next, xs)
                _ =>
                    return inner
        _ =>
            return Group(inner, slots)

define available(v : Valence) : Valence !{} =
    case v
        Group(inner, slots) =>
            group(inner, slots)
        _ =>
            return v

define orient(side : C.Direction, required : D.Option[C.Direction]) : Bool !{} =
    case required
        D.None =>
            return true
        D.Some(d) =>
            C.Direction.eq(side, d)
```

## Composing across a clause boundary

When a matrix predicate takes a clausal argument, composition can make the
embedded clause's remaining arguments available in the matrix multiset,
which is how an argument of the embedded verb comes to scramble into the
matrix clause. If the primary has the slots $U_1 \ldots U_b\ Y\ U'_1 \ldots
U'_a$ and the secondary has the result $Y$ and the slots $V_1 \ldots V_n$,
the result has the slots

$$U_1 \ldots U_b\ V_1 \ldots V_n\ U'_1 \ldots U'_a,$$

and its interpretation applies the embedded predicate to its $n$ arguments
at the position in the matrix term that the embedded clause occupies, as
[`compose_at`](semantics.qvr.md#applying-a-rule-directly-to-terms) computes
it. Application is the case $n = 0$.

`combine` takes the direction of the argument relative to the functor, the
index of the slot to fill, and the two constituents with the functor first.
It fails if the index is out of range, if the slot's category does not unify
with the result of the secondary, or if the slot requires the other
direction. It also fails if the secondary has a nested group of its own,
since its inner arguments are then not available for transfer.

A grammar can further restrict composition by specifying which intermediate
categories $Y$ it admits, through the function `can_compose`. The
restriction in (8c) of the paper, for instance, excludes noun phrases from
this position in composition while leaving application unrestricted.

```qvr
#! Pass the functor first for both application and composition. Only
#! composition transfers open roles and checks the grammar's restriction on
#! Y.
export define combine(side : C.Direction, index : Int, can_compose : C.Category -> Bool !{}, primary : Predicate, secondary : Predicate) : D.Option[Predicate] !{} =
    let Frame(v, f) = primary
    let Frame(w, g) = secondary
    let a <- available(v)
    let b <- available(w)
    case (a, b)
        (Group(inner, xs), Complete(y)) =>
            fill(side, index, inner, xs, f, y, D.Nil, g)
        (Group(inner, xs), Group(Complete(y), ys)) =>
            let ok <- can_compose(y)
            if ok then
                fill(side, index, inner, xs, f, y, ys, g)
            else
                return D.None
        _ =>
            return D.None

define fill(d : C.Direction, i : Int, next : Valence, xs : D.List[Slot], f : L.Lambda.Term, y : C.Category, ys : D.List[Slot], g : L.Lambda.Term) : D.Option[Predicate] !{} =
    let slot <- D.nth[Slot](xs, i)
    case slot
        D.Some(Need(required, category)) =>
            let oriented <- orient(d, required)
            let matches <- C.matches(category, y)
            if oriented && matches then
                let before <- D.take[Slot](i, xs)
                let after <- D.drop[Slot](i + 1, xs)
                let tail <- D.append[Slot](ys, after)
                let remaining <- D.append[Slot](before, tail)
                let output <- group(next, remaining)
                let count <- D.length[Slot](ys)
                let rest <- D.length[Slot](after)
                let term <- S.compose_at(i, count, rest, f, g)
                case term
                    D.Some(m) =>
                        return D.Some(Frame(output, m))
                    D.None =>
                        return D.None
            else
                return D.None
        D.None =>
            return D.None

#! Recover the propositional meaning once the predicate has combined with all
#! its arguments.
export define finish(p : Predicate) : D.Option[G.Sign[C.Category]] !{} =
    let Frame(v, m) = p
    let current <- available(v)
    case current
        Complete(y) =>
            let normal <- L.Lambda.Term.normalize(m)
            return D.Some(G.Paired(y, normal))
        _ =>
            return D.None
```

## Information structure

Word order that is free with respect to argument structure is typically not
free with respect to discourse. In Turkish, the position of a constituent
relative to the verb tends to reflect its role in the discourse, e.g. as
topic or focus, so the two orders above are not interchangeable in context
([Hoffman, 1995](https://doi.org/10.3115/976973.977008)). The head of a
constituent with respect to argument structure may also differ from its head
with respect to [information structure](https://en.wikipedia.org/wiki/Information_structure).

To represent the latter, Hoffman pairs each constituent with an *ordering
category*, which specifies a sequence of positions, distinguishing, for
instance, topic, focus, and ground. Each position names a direction and a
category. A feature on a position can require an evoked referent, and an
optional position can carry a default interpretation, which `skip` supplies
when the position is passed over.

```qvr
#! The ordering category specifies the order of the positions and, for each
#! optional position, the interpretation to use if it is skipped.
export family Position : Type
    constructor Require : C.Direction * C.Category * D.Option[L.Lambda.Term] -> Position

export family Order : Type
    constructor Template : C.Category * D.List[Position] * L.Lambda.Term -> Order

export family Constituent : Type
    constructor Paired : Predicate * Order -> Constituent

export family Operation : Type
    constructor Attach : C.Direction -> Operation
    constructor Identity : L.Lambda.Term -> Operation

export define skip(c : Constituent) : D.Option[Constituent] !{} =
    case c
        Paired(p, Template(x, D.Cons(Require(_, _, D.Some(default_value)), rest), f)) =>
            return D.Some(Paired(p, Template(x, rest, L.App(f, default_value))))
        _ =>
            return D.None

define attach(side : C.Direction, functor : Order, argument : Order) : D.Option[Order] !{} =
    case (functor, argument)
        (Template(x, D.Cons(Require(d, y, _), rest), f), Template(z, D.Nil, g)) =>
            let oriented <- C.Direction.eq(side, d)
            let matches <- C.matches(y, z)
            if oriented && matches then
                return D.Some(Template(x, rest, L.App(f, g)))
            else
                return D.None
        _ =>
            return D.None

define order(step : Operation, left : Order, right : Order) : D.Option[Order] !{} =
    case step
        Attach(C.Right) =>
            attach(C.Right, left, right)
        Attach(C.Left) =>
            attach(C.Left, right, left)
        Identity(op) =>
            case (left, right)
                (Template(x, D.Nil, f), Template(y, D.Nil, g)) =>
                    let unified <- C.unify(x, y)
                    case unified
                        D.Some(z) =>
                            return D.Some(Template(z, D.Nil, L.App(L.App(op, f), g)))
                        D.None =>
                            return D.None
                _ =>
                    return D.None
```

An inference about argument structure and the corresponding inference about
information structure must combine the same adjacent constituents
([Hoffman, 1995, §§4–5, Figures 1–2](https://doi.org/10.3115/976973.977008)).
`join` thus takes one step of each kind and succeeds only if both do. For
the ordering categories, the step is one of two operations. `Attach` applies
an ordering functor to a constituent whose own ordering category is
complete, provided that the constituent occurs on the side the functor's
next position names and has the category it seeks. `Identity` combines two
complete ordering categories that unify, applying an operator supplied by
the grammar to their interpretations.

In the [ordering examples](examples/scrambling.qvr.md#ordering-categories),
placing the subject on the wrong side blocks attachment even when its
category satisfies the predicate's argument structure.

```qvr
#! The two structures can differ in their heads, though they share the same
#! leaves. Pass the constituents in surface order and require both inferences
#! to succeed.
export define join(side : C.Direction, index : Int, can_compose : C.Category -> Bool !{}, step : Operation, left : Constituent, right : Constituent) : D.Option[Constituent] !{} =
    let Paired(p, a) = left
    let Paired(q, b) = right
    let discourse <- order(step, a, b)
    case discourse
        D.Some(o) =>
            case side
                C.Right =>
                    let result <- combine(side, index, can_compose, p, q)
                    assemble(result, o)
                C.Left =>
                    let result <- combine(side, index, can_compose, q, p)
                    assemble(result, o)
        D.None =>
            return D.None
where
    define assemble(result : D.Option[Predicate], template : Order) : D.Option[Constituent] !{} =
        case result
            D.Some(predicate) =>
                return D.Some(Paired(predicate, template))
            D.None =>
                return D.None
```

The operations here replay one step at a time and return `None` for a step
the grammar does not license, as the [category operations](rules.qvr.md) do
for directional categories. The [word-order grammars](examples/word_order.qvr.md)
count the derivations of each order in a chart, and the
[scrambling examples](examples/scrambling.qvr.md) check the interpretations.

## References

- Hoffman, B. (1995). Integrating "free" word order syntax and information structure. *Seventh Conference of the European Chapter of the Association for Computational Linguistics*, 245–252. [doi:10.3115/976973.977008](https://doi.org/10.3115/976973.977008)
