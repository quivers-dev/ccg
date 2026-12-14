# Which derivations does a normal form retain?

Composition makes derivations plentiful. There are two ways to derive $X$
from the sequence $X/Y$, $Y/Z$, $Z$: we can compose the first two functors
and apply the result to $Z$, or we can first apply $Y/Z$ to $Z$ and then
apply $X/Y$ to the resulting $Y$. Both assign the sequence the
interpretation $f\ (g\ a)$. For a chain of $n$ such functors followed by
their final argument, every binary bracketing is a derivation, and the
number of bracketings of $n + 1$ items is the
[Catalan number](https://en.wikipedia.org/wiki/Catalan_number)

$$C_n = \frac{1}{n+1}\binom{2n}{n},$$

which grows exponentially in $n$. Since the derivations do not differ in
interpretation, this is often termed *spurious ambiguity*.

A *normal form* selects one derivation from each class of derivations with
the same interpretation, so that a parser can discard the others without
losing a reading. [Eisner (1996)](https://doi.org/10.3115/981863.981874)
shows that, for a grammar with application and composition, a restriction
on which constituents can serve as the primary premise of a rule suffices
and can be checked locally. This module implements that restriction and its
extensions by [Hockenmaier and Bisk (2010)](https://aclanthology.org/C10-1053/)
in two forms: (i) chart signatures that record how each constituent was
derived; and (ii) a predicate on rule histories that the
[proof checker](proof.qvr.md) consults at each step of an explicit
derivation.

## The directional restriction

Of the two derivations above, [Eisner (1996, §4, (7)–(11))](https://doi.org/10.3115/981863.981874)
excludes the first, in which the result of a forward composition serves as
the primary premise of a forward rule. Stated for both directions, the
restriction is as follows.

> A constituent derived by forward composition cannot be the primary premise
> of forward application or forward composition, and a constituent derived
> by backward composition cannot be the primary premise of backward
> application or backward composition.

The effect is to prefer right-branching derivations for forward chains and
left-branching derivations for backward chains. To enforce the restriction,
a chart item carries a fourth component that records the last rule used to
derive it. In the degree-one chart, `fc` and `bc` mark the results of
forward and backward composition, respectively, and lexical entries and the
results of application bear the mark `ot`. Each rule is then instantiated
only for the marks it admits on its primary premise, while the mark on the
secondary premise is unconstrained.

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

The three marks suffice when composition is unbounded in degree or limited
to degree one. When a grammar bounds the degree at some $k > 1$, whether a
functor can serve as the primary premise may depend on the degree of the
preceding step as well as its direction. And once a grammar admits type
raising, a category no longer determines its own origin. A lexical entry and
the result of raising can both have the category $T/(T\backslash X)$, for
instance, though only the latter is subject to the constraints on raised
categories.

We thus record a *history* for each constituent, which names the last rule
used to derive it together with that rule's direction and degree. The
[proof checker](proof.qvr.md#licensing-a-binary-step) passes the histories
of the two premises, along with the step being attempted, to the predicate
defined in the next section. For a history $h$ and a direction $d$, we write

$$\deg_d(h) = n \text{ if } h = \mathbf{B}^n_d, \qquad \deg_d(h) = 0 \text{ otherwise,}$$

so that $\deg_d(h) > 0$ just in case the constituent was derived by a
composition of positive degree in direction $d$. Application is the case
$\mathbf{B}^0_d$.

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
selecting a normal form. In the statements below, $h_1$ and $h_2$ are the
histories of the primary and secondary premises, and the step being
attempted is a composition $\mathbf{B}^n_d$ unless we say otherwise. Every
policy rejects a composition of negative degree and a D step of degree less
than one.

`All` accepts every other step. `Eisner` imposes the directional
restriction, $\deg_d(h_1) = 0$, and its extension to substitution in (18) of
the paper, which requires $\deg_d(h_1) < 2$ of the primary premise of
$\mathbf{S}_d$.

`Bounded` distinguishes previous steps by degree, implementing constraints
1–3 of [Hockenmaier and Bisk (2010, §4.1)](https://aclanthology.org/C10-1053/).
It rejects the step if any of the following holds:

1. $\deg_d(h_1) > 0$ and $n \le 1$, that is, the result of a composition is
   the primary premise of application or of composition at degree one;
2. $\deg_d(h_1) = 1$, that is, the result of a composition at degree one is
   the primary premise of any step in the same direction; or
3. $\deg_d(h_2) > 1$ and $n > \deg_d(h_2)$, that is, the result of a
   composition at degree $m > 1$ is the secondary premise of a composition
   at a higher degree.

The first two conditions together reduce to the directional restriction when
every composition has degree one. They differ from it in allowing the result
of $\mathbf{B}^m_d$ with $m > 1$ to be the primary premise of
$\mathbf{B}^n_d$ with $n > 1$, which a degree bound can make the only
derivation available.

For grammars with type raising, `BoundedRaising` adds constraints 4–6 of
§4.2 of the paper and the restriction in §2 on crossing into an argument
raised in the opposite direction. In addition to the three conditions above,
it rejects (i) application whose primary premise was raised in the direction
of the rule; (ii) a composition whose primary premise was raised in its
direction and whose secondary premise results from a composition of higher
degree in the opposite direction; (iii) a composition at degree one whose
secondary premise was raised in the opposite direction; and (iv) raising the
result of a coordination. It also fixes the relative order in which initial
and final punctuation attach, by rejecting the attachment of a final mark to
a constituent that an initial mark has just attached to.

Under `Inert`, the result of substitution, of D, or of a composition of
positive degree cannot immediately serve as the primary premise of
application, composition, substitution, or D. The implementation checks the
rule most recently applied to the premise, giving the local effect of the
restriction that [Hoyt and Baldridge (2008, §§4.2–4.3, (43)–(46),
(54)–(57))](https://aclanthology.org/P08-1038/) state on the type-logical
proof. The inert status of a [slash in O-CCG](openccg.qvr.md) is a separate
property of the category.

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

A potential worry about the directional restriction is that it presupposes
the excluded derivation has an admissible counterpart. While this holds
when the degree of composition is unbounded, a degree bound can remove the
counterpart. Suppose the maximum degree is two, and consider three
expressions for which one bracketing requires two consecutive compositions
of degree two and the other requires a composition of degree three.
Excluding the first bracketing would then eliminate the only available
derivation.

Both chart grammars below bound the degree at two. To retain the derivation
just described, `BoundedTwo` distinguishes degrees one and two with the
marks `fc2` and `bc2`, where `GeneralizedNormalForm` records only the
direction. The [extension example](examples/extensions.qvr.md#changing-the-normal-form-at-a-fixed-degree-bound)
gives a sequence on which the two charts disagree.

[Eisner (1996, §5)](https://doi.org/10.3115/981863.981874) proposes a parser
for restricted grammars that groups derivations into equivalence classes
directly. `BoundedTwo` is more modest. It checks only the rule history of
the primary premise, which at this bound amounts to the first two conditions
of `Bounded`, since the third requires a composition of degree three or
more.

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

The histories defined here label the nodes of the trees that the
[proof inspector](proof.qvr.md#inspecting-a-proof) returns. To test whether
two particular derivations fall in the same equivalence class, compare their
skeletons with the [dependency analysis](dependencies.qvr.md#equivalent-derivations).

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Hockenmaier, J., & Bisk, Y. (2010). Normal-form parsing for combinatory categorial grammars with generalized composition and type-raising. *Proceedings of the 23rd International Conference on Computational Linguistics (Coling 2010)*, 465–473. [aclanthology.org/C10-1053](https://aclanthology.org/C10-1053/)
- Hoyt, F., & Baldridge, J. (2008). A logical basis for the D combinator and normal form in CCG. *Proceedings of ACL-08: HLT*, 326–334. [aclanthology.org/P08-1038](https://aclanthology.org/P08-1038/)
