# Multiset-CCG

If a transitive verb can combine with its subject and object in either order,
how do we determine which noun phrase fills which role? In [Hoffman (1995),
§3, (6)–(8)](https://aclanthology.org/E95-1034/), case can distinguish the
two arguments even if each can occur on either side of the verb.

## Extending a chart with a lexicon

Each `Bag` adds an argument position to the functor. A lexical entry can
restrict the position to the left or the right, or it can leave the direction
unspecified. In both `Application` and `Composition`, we can discharge an
argument beneath as many as two others. Composition can also transfer up to
three arguments from the secondary functor.

To change either bound, instantiate the two rules of `Schema` directly. [The
two sample grammars](examples/word_order.qvr.md) hold the lexical assignments
fixed to test which dependencies require composition.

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

The two arguments of a transitive verb can belong to the same category
without filling the same semantic role. We index occurrences of a category
in the argument list so that a proof specifies which compatible position
an expression fills, even if the category and permitted direction are the
same for both positions. [Two indistinguishable categories](examples/scrambling.qvr.md#multiplicity)

A function may return another function that still requires arguments. In this
case the arguments of the latter become available only once those of the
former have been discharged. This is the effect of the nested argument groups
that constrain extraction in [Hoffman (1995), §5.3, Figure
3](https://aclanthology.org/E95-1034/).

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
embedded clause's remaining arguments available in the matrix multiset. In
the [interpretation of this step](semantics.qvr.md#applying-a-rule-directly-to-terms),
we apply the embedded predicate to those arguments at the position in the
matrix term occupied by the embedded clause.

A grammar can also restrict composition by specifying which intermediate
categories `Y` it admits. The restriction in (8c), for instance, excludes
noun phrases from this position in composition while leaving application
unrestricted.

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

The head of a constituent with respect to argument structure may differ from
its head with respect to information structure. To represent the latter, an
ordering category specifies a sequence of positions, distinguishing, for
instance, topic, focus, and ground. A feature on a position can require an
evoked referent, and an optional position can carry a default interpretation.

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
information structure must combine the same adjacent constituents ([Hoffman
1995, §§4–5, Figures 1–2](https://aclanthology.org/E95-1034/)). An ordering
functor requires a completed argument. When both ordering categories are
complete and compatible, the identity rule combines their interpretations
using an operator specified by the grammar. In the [ordering examples](examples/scrambling.qvr.md#ordering-categories),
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
