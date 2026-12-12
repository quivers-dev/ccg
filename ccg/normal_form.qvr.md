# Which derivations does a normal form retain?

There are two ways to derive `X` from the sequence `X/Y`, `Y/Z`, `Z`. We can
compose the first two functors and apply the result to `Z`, or we can first
apply `Y/Z` to `Z` and then apply `X/Y` to the resulting `Y`. [Eisner (1996),
§4, (7)–(11)](https://aclanthology.org/P96-1011/) excludes the first
derivation by recording how the primary functor was formed.

In the degree-one chart, `fc` and `bc` mark the results of forward and
backward composition, respectively. Lexical entries and the results of
application bear the mark `ot`.

```qvr
# A forward composition cannot be the primary premise of a forward rule, and
# a backward composition cannot be the primary premise of a backward rule.

import categorial as C

export deduction signature NormalForm
    extends C.Categorial
    atoms ot, fc, bc
    rule fwd_app_ot : span(I, K, Fwd(X, Y), ot), span(K, J, Y, R) |- span(I, J, X, ot)
    rule fwd_app_bc : span(I, K, Fwd(X, Y), bc), span(K, J, Y, R) |- span(I, J, X, ot)
    rule bwd_app_ot : span(I, K, Y, L), span(K, J, Bwd(X, Y), ot) |- span(I, J, X, ot)
    rule bwd_app_fc : span(I, K, Y, L), span(K, J, Bwd(X, Y), fc) |- span(I, J, X, ot)
    rule fwd_comp_ot : span(I, K, Fwd(X, Y), ot), span(K, J, Fwd(Y, Z), R) |- span(I, J, Fwd(X, Z), fc)
    rule fwd_comp_bc : span(I, K, Fwd(X, Y), bc), span(K, J, Fwd(Y, Z), R) |- span(I, J, Fwd(X, Z), fc)
    rule bwd_comp_ot : span(I, K, Bwd(Y, Z), L), span(K, J, Bwd(X, Y), ot) |- span(I, J, Bwd(X, Z), bc)
    rule bwd_comp_fc : span(I, K, Bwd(Y, Z), L), span(K, J, Bwd(X, Y), fc) |- span(I, J, Bwd(X, Z), bc)
    rule fwd_cross_ot : span(I, K, Fwd(X, Y), ot), span(K, J, Bwd(Y, Z), R) |- span(I, J, Bwd(X, Z), fc)
    rule fwd_cross_bc : span(I, K, Fwd(X, Y), bc), span(K, J, Bwd(Y, Z), R) |- span(I, J, Bwd(X, Z), fc)
    rule bwd_cross_ot : span(I, K, Fwd(Y, Z), L), span(K, J, Bwd(X, Y), ot) |- span(I, J, Fwd(X, Z), bc)
    rule bwd_cross_fc : span(I, K, Fwd(Y, Z), L), span(K, J, Bwd(X, Y), fc) |- span(I, J, Fwd(X, Z), bc)
```

## Tracking degree and origin

When the grammar bounds the degree of composition, whether a functor can
serve as the primary premise may depend on the degree of a preceding step as
well as its direction. The category can also leave its origin open. For
instance, a lexical entry and the result of type raising can both have
category `T/(T\X)`, so the [proof checker](proof.qvr.md#licensing-a-binary-step)
uses the rule that derived the premise.

```qvr
#! Record the last rule used to derive the category. A lexical quantifier can
#! have the shape of a raised expression without having undergone raising.
export family History : Type deriving (Eq, Show)
    constructor Lexical : History
    constructor B : C.Direction * Int -> History
    constructor Substituted : C.Direction -> History
    constructor Distributed : C.Direction * Int -> History
    constructor Raised : C.Direction -> History
    constructor Coordinated : History
    constructor Changed : History
    constructor Punctuated : C.Direction -> History

#! The bounded policies distinguish degrees of composition. Inert bars the
#! result of any positive-degree B, S, or D step from serving as the next
#! primary functor.
export family Policy : Type deriving (Eq, Show)
    constructor All : Policy
    constructor Eisner : Policy
    constructor Bounded : Policy
    constructor BoundedRaising : Policy
    constructor Inert : Policy

define degree(h : History, d : C.Direction) : Int !{} =
    case h
        B(side, n) =>
            let same <- C.Direction.eq(side, d)
            return select(same, n, 0)
        _ =>
            return 0

define active(h : History) : Bool !{} =
    case h
        B(_, n) =>
            return n == 0
        Substituted(_) =>
            return false
        Distributed(_, _) =>
            return false
        _ =>
            return true
```

## Local restrictions

The grammar determines the degree bound independently of the policy for
selecting a normal form. `All` accepts any well-formed application of a rule.
`Eisner` imposes the directional restriction and its extension to S in (18),
and `Bounded` distinguishes previous steps by degree, implementing
constraints 1–3. [Hockenmaier and Bisk (2010), §4.1](https://aclanthology.org/C10-1053/)

For grammars with type raising, `BoundedRaising` adds constraints 4–6 in §4.2
and the restriction in §2 on crossing into an argument raised in the opposite
direction. It also fixes the relative order in which initial and final
punctuation attach.

Under `Inert`, the result of positive-degree B, S, or D cannot immediately
serve as the primary functor in application, composition, S, or D. The
implementation checks the rule most recently applied to the premise, giving
the local effect of the restriction on the type-logical proof. The inert
status of a [slash in O-CCG](openccg.qvr.md) is a separate property of the
category. [Hoyt and Baldridge (2008), §§4.2–4.3, (43)–(46), (54)–(57)](https://aclanthology.org/P08-1038/)

```qvr
#! Pass the primary premise first, even when it occurs on the right.
#! example "bounded and unbounded histories separate":
#!     expect not allows(Eisner, B(C.Right, 2), B(C.Right, 2), Lexical)
#!     expect allows(Bounded, B(C.Right, 2), B(C.Right, 2), Lexical)
#!     expect not allows(Bounded, B(C.Left, 3), Lexical, B(C.Left, 2))
#!     expect allows(Bounded, B(C.Left, 2), Lexical, B(C.Left, 3))
#!     expect not allows(Bounded, B(C.Left, 2), B(C.Left, 1), Lexical)
#!     expect not allows(Bounded, B(C.Left, 0), B(C.Left, 2), Lexical)
#!     expect allows(Eisner, Substituted(C.Right), B(C.Right, 1), Lexical)
#!     expect not allows(Eisner, Substituted(C.Right), B(C.Right, 2), Lexical)
#! example "grammatical raising is distinct from a lexical category":
#!     expect not allows(BoundedRaising, B(C.Right, 0), Raised(C.Right), Lexical)
#!     expect allows(BoundedRaising, B(C.Right, 0), Lexical, Lexical)
#!     expect not allows(BoundedRaising, B(C.Right, 1), Raised(C.Right), B(C.Left, 2))
#!     expect not allows(BoundedRaising, B(C.Right, 1), Lexical, Raised(C.Left))
#!     expect not allows(BoundedRaising, Raised(C.Left), Coordinated, Lexical)
#!     expect not allows(Inert, B(C.Left, 0), Distributed(C.Right, 1), Lexical)
export define allows(policy : Policy, step : History, primary : History, secondary : History) : Bool !{} =
    case (policy, step)
        (_, B(_, n)) if n < 0 =>
            return false
        (_, Distributed(_, n)) if n < 1 =>
            return false
        (All, _) =>
            return true
        (Inert, B(_, _)) =>
            active(primary)
        (Inert, Distributed(_, _)) =>
            active(primary)
        (Inert, Substituted(_)) =>
            active(primary)
        (Eisner, B(d, _)) =>
            let n <- degree(primary, d)
            return n == 0
        (Eisner, Substituted(d)) =>
            let n <- degree(primary, d)
            return n < 2
        (BoundedRaising, Raised(_)) =>
            let conjoined <- History.eq(primary, Coordinated)
            return not conjoined
        (BoundedRaising, Punctuated(C.Right)) =>
            let initial <- History.eq(primary, Punctuated(C.Left))
            return not initial
        (_, B(d, n)) =>
            let first <- degree(primary, d)
            let second <- degree(secondary, d)
            let banned = (first > 0 && n <= 1) || first == 1 || (second > 1 && n > second)
            let raising <- Policy.eq(policy, BoundedRaising)
            if raising then
                let raised <- History.eq(primary, Raised(d))
                case secondary
                    B(other, m) =>
                        let same <- C.Direction.eq(d, other)
                        return not (banned || (raised && (n == 0 || (not same && m > n))))
                    Raised(other) =>
                        let same <- C.Direction.eq(d, other)
                        return not (banned || (raised && n == 0) || (not same && n == 1))
                    _ =>
                        return not (banned || (raised && n == 0))
            else
                return not banned
        _ =>
            return true
```

## Comparing charts

In both [chart grammars](examples/extensions.qvr.md) the maximum degree of
composition is two. Suppose one bracketing of three expressions requires two
consecutive compositions of degree two and the other bracketing requires a
composition of degree three. Excluding the first bracketing would then
eliminate the only available derivation. To retain it, `BoundedTwo`
distinguishes degrees one and two where `GeneralizedNormalForm` records only
the direction.

A degree bound can thus block the bracketing preferred in pure CCG while
permitting another. Eisner proposes a parser that groups derivations into
equivalence classes for restricted grammars. `BoundedTwo` only checks the
rule history of each premise in a chart. [Eisner (1996), §5](https://aclanthology.org/P96-1011/)

```qvr
# The same degree-two rules yield the same category under both policies,
# though the policies associate different histories with it.
export index Tag = ot | fc | bc | fc2 | bc2

export deduction signature DegreeTwo
    extends NormalForm
    atoms fc2, bc2
    rule forward_two[n : Nat, p : Tag, q : Tag, e : C.Dir, f : C.Dir] : span(I, K, Fwd(X, Y), p), span(K, J, f(e(Y, U), V), R) |- span(I, J, f(e(X, U), V), q)
    rule backward_two[n : Nat, p : Tag, q : Tag, e : C.Dir, f : C.Dir] : span(I, K, f(e(Y, U), V), L), span(K, J, Bwd(X, Y), p) |- span(I, J, f(e(X, U), V), q)

#! Apply the directional restriction to mixed spines of degrees two and three
#! as well as to the homogeneous cases.
export deduction signature GeneralizedNormalForm
    extends DegreeTwo
    rules forward_two[n == 2, p in {ot, bc}, q in {fc}], backward_two[n == 2, p in {ot, fc}, q in {bc}]
    rule forward_three[n : Nat, p : Tag, e : C.Dir, f : C.Dir, g : C.Dir] : span(I, K, Fwd(X, Y), p), span(K, J, g(f(e(Y, U), V), W), R) |- span(I, J, g(f(e(X, U), V), W), fc)
    rule backward_three[n : Nat, p : Tag, e : C.Dir, f : C.Dir, g : C.Dir] : span(I, K, g(f(e(Y, U), V), W), L), span(K, J, Bwd(X, Y), p) |- span(I, J, g(f(e(X, U), V), W), bc)
    rules forward_three[n == 3, p in {ot, bc}], backward_three[n == 3, p in {ot, fc}]

#! At bound two, the result of B² can serve as the primary premise of another
#! B² in the same direction, but it cannot do so for application or B¹ in
#! that direction.
export deduction signature BoundedTwo
    extends DegreeTwo
    rules forward_two[n == 2, p in {ot, bc, fc2, bc2}, q in {fc2}], backward_two[n == 2, p in {ot, fc, bc2, fc2}, q in {bc2}]
    rule forward_after_two[n : Nat, e : C.Dir] : span(I, K, Fwd(X, Y), bc2), span(K, J, Y |e Z ... n, R) |- span(I, J, X |e Z ... n, fc)
    rule backward_after_two[n : Nat, e : C.Dir] : span(I, K, Y |e Z ... n, L), span(K, J, Bwd(X, Y), fc2) |- span(I, J, X |e Z ... n, bc)
    rules forward_after_two[n == 1], backward_after_two[n == 1]
    rule forward_after_two_apply : span(I, K, Fwd(X, Y), bc2), span(K, J, Y, R) |- span(I, J, X, ot)
    rule backward_after_two_apply : span(I, K, Y, L), span(K, J, Bwd(X, Y), fc2) |- span(I, J, X, ot)
```
