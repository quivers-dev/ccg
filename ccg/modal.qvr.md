# Slash modalities

A grammar that admits crossed composition for one construction admits it
for every category that fits the rule. English appears to need backward
crossed composition for heavy noun phrase shift, for instance, but the
unrestricted rule also derives orders that English does not allow. One
response is to
restrict the rule in the grammar, at the cost of a rule inventory that
differs from language to language. [Baldridge and Kruijff (2003)](https://doi.org/10.3115/1067807.1067836)
instead place the restriction in the lexicon. Each slash bears a *modality*
that states which rules it may take part in, so that the rules themselves
can be the same for every grammar.

This module provides the four modalities of that proposal and the rules
relativized to them: application, composition at degrees one and two,
substitution, the D combinator, and type raising. It also provides the test
on a single pair of modes that the [category operations](rules.qvr.md) use
outside a chart. The signatures extend `Modalities` from
[`categorial`](https://github.com/quivers-dev/categorial/blob/main/categorial.qvr.md),
which supplies the constructors `ModeFwd(p, X, Y)` and `ModeBwd(p, X, Y)`
for a slash of mode `p`.

## The four modes

Composition involves two structural capabilities: reassociating a sequence
of functors, which harmonic composition requires, and permuting it, which
crossed composition requires. A mode grants a subset of the two. Writing
$\mathcal{L}(p)$ for the set of rule types that a slash of mode $p$
licenses, in addition to application, we have

$$\mathcal{L}(\star) = \emptyset, \qquad \mathcal{L}(\diamond) = \lbrace \text{harmonic} \rbrace, \qquad \mathcal{L}(\times) = \lbrace \text{crossed} \rbrace, \qquad \mathcal{L}(\cdot) = \lbrace \text{harmonic}, \text{crossed} \rbrace.$$

The signatures name the four `Star`, `Harmonic`, `Crossed`, and `Free`.
Ordered by inclusion of their license sets, they form the hierarchy of
[Baldridge and Kruijff (2003, §4)](https://doi.org/10.3115/1067807.1067836),
with $\star$ the most restrictive mode and $\cdot$ the most permissive:

```mermaid
graph TD
    star["Star: application only"] --> harmonic["Harmonic: adds harmonic composition"]
    star --> crossed["Crossed: adds crossed composition"]
    harmonic --> free["Free: adds both"]
    crossed --> free
```

All four modes admit application. A rule of type $k$ applies to a primary
slash of mode $p$ and a participating secondary slash of mode $q$ just in
case $k \in \mathcal{L}(p) \cap \mathcal{L}(q)$. Thus even if the primary
slash is free, a star on the participating slash of the secondary functor
blocks composition. When both slashes license the rule, the resulting slash
bears the mode of the rule itself, so that composing two free slashes
harmonically yields a harmonic slash:

$$\frac{X/_{p} Y \qquad Y/_{q} Z}{X/_{\diamond} Z}\ {>}\mathbf{B} \quad p, q \in \lbrace \diamond, \cdot \rbrace \qquad\qquad \frac{X/_{p} Y \qquad Y\backslash_{q} Z}{X\backslash_{\times} Z}\ {>}\mathbf{B}_\times \quad p, q \in \lbrace \times, \cdot \rbrace$$

The backward rules are symmetric. The
[combinator tests](examples/combinators.qvr.md#testing-permissions-on-the-two-premises)
vary the mode on one premise and check the mode on the result.

```qvr
# Even when both slashes are free, the resulting slash bears the mode of the
# rule that combined them.

import categorial as C
import std.data as D

export index Permission = Star | Harmonic | Crossed | Free

export deduction signature Inventory
    extends C.Modalities
    atoms Star, Harmonic, Crossed, Free

export deduction signature ModalApplication
    extends Inventory
    rule forward[p : Permission] : span(I, K, ModeFwd(p, X, Y)), span(K, J, Y) |- span(I, J, X)
    rule backward[p : Permission] : span(I, K, Y), span(K, J, ModeBwd(p, X, Y)) |- span(I, J, X)
    rules forward[p in Permission], backward[p in Permission]

export deduction signature ModalComposition
    extends ModalApplication
    rule forward_harmonic[p : Permission, q : Permission] : span(I, K, ModeFwd(p, X, Y)), span(K, J, ModeFwd(q, Y, Z)) |- span(I, J, ModeFwd(Harmonic, X, Z))
    rule forward_crossed[p : Permission, q : Permission] : span(I, K, ModeFwd(p, X, Y)), span(K, J, ModeBwd(q, Y, Z)) |- span(I, J, ModeBwd(Crossed, X, Z))
    rule backward_harmonic[p : Permission, q : Permission] : span(I, K, ModeBwd(q, Y, Z)), span(K, J, ModeBwd(p, X, Y)) |- span(I, J, ModeBwd(Harmonic, X, Z))
    rule backward_crossed[p : Permission, q : Permission] : span(I, K, ModeFwd(q, Y, Z)), span(K, J, ModeBwd(p, X, Y)) |- span(I, J, ModeFwd(Crossed, X, Z))
    rules forward_harmonic[p in {Harmonic, Free}, q in {Harmonic, Free}], backward_harmonic[p in {Harmonic, Free}, q in {Harmonic, Free}]
    rules forward_crossed[p in {Crossed, Free}, q in {Crossed, Free}], backward_crossed[p in {Crossed, Free}, q in {Crossed, Free}]
```

## Generalized composition

In a composition of degree two, the secondary functor
$(Y|_{q} Z)|_{m} W$ has two slashes that could bear on which rule applies.
We check the inner one, which is adjacent to the category $Y$ that the
primary seeks, and we preserve the direction and mode of the outer one
([Kuhlmann, Koller, & Satta, 2010, §4.1, Figure 4](https://aclanthology.org/P10-1055/)):

$$\frac{X/_{p} Y \qquad (Y|_{q} Z)|_{m} W}{(X|_{k} Z)|_{m} W} \qquad k \in \mathcal{L}(p) \cap \mathcal{L}(q),$$

where $k$ is harmonic if the inner slash points forward and crossed if it
points backward, and the inner slash of the result bears the corresponding
mode. A star on the outer slash thus survives the composition.

A composition whose transferred slashes point in different directions
could also be classified by its outer slash or by all of its slashes. The
[category operations](rules.qvr.md#harmonic-and-crossed-steps) provide the
two other criteria, and the [recursive rules](spines.qvr.md#modal-b) extend
the criterion used here to any degree.

```qvr
export index ModalDir = ModeFwd | ModeBwd

#! The inner slash determines which rule applies, leaving the direction and
#! mode of the outer slash unchanged.
export deduction signature ModalGeneralized
    extends ModalComposition
    rule forward_two[n : Nat, e : ModalDir, i : ModalDir, p : Permission, q : Permission, r : Permission] : span(I, K, ModeFwd(p, X, Y)), span(K, J, e(M, i(q, Y, Z), W)) |- span(I, J, e(M, i(r, X, Z), W))
    rule backward_two[n : Nat, e : ModalDir, i : ModalDir, p : Permission, q : Permission, r : Permission] : span(I, K, e(M, i(q, Y, Z), W)), span(K, J, ModeBwd(p, X, Y)) |- span(I, J, e(M, i(r, X, Z), W))
    rules forward_two[n == 2, i in {ModeFwd}, p in {Harmonic, Free}, q in {Harmonic, Free}, r in {Harmonic}], backward_two[n == 2, i in {ModeBwd}, p in {Harmonic, Free}, q in {Harmonic, Free}, r in {Harmonic}]
    rules forward_two[n == 2, i in {ModeBwd}, p in {Crossed, Free}, q in {Crossed, Free}, r in {Crossed}], backward_two[n == 2, i in {ModeFwd}, p in {Crossed, Free}, q in {Crossed, Free}, r in {Crossed}]
```

## Modal substitution

In substitution, three slashes are involved: the two that take the shared
argument and the inner slash of the primary. We follow the
[forward](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/grammar/ForwardSubstitution.java#L42-L54)
and
[backward](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/grammar/BackwardSubstitution.java#L42-L54)
substitution rules of OpenCCG, which require both functors to seek the
shared argument on the same side:

$$\frac{(X/_{r} Y)|_{p} Z \qquad Y|_{q} Z}{X|_{p} Z} \qquad\qquad \frac{Y|_{q} Z \qquad (X\backslash_{r} Y)|_{p} Z}{X|_{p} Z}$$

The primary's inner slash determines which functor comes first. If this
slash points in the same direction as the two outer slashes, the rule is
harmonic, and all three modes must license harmonic combination. Otherwise
the rule is crossed, and all three must license crossed combination.

As can be seen in the [three checks and the copy of the argument
stack](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/grammar/AbstractSubstitutionRule.java#L65-L85),
the result retains the mode $p$ of the outer primary slash, even if that
slash is free. In this respect substitution differs from composition, whose
result bears the mode of the rule.

We restrict OpenCCG's
[inventory](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/synsem/SlashMode.java#L245-L300)
here to four modes, assuming that the slashes are active and that the two
occurrences of the argument are syntactically identical. The
[eight-mode signature](openccg.qvr.md) allows a slash to specify a preferred
direction and an activity status. The comparison leaves aside variables over
modes, head selection, and logical forms.

```qvr
export deduction signature ModalSubstitution
    extends ModalApplication
    rule substitute_right[e : ModalDir, p : Permission, r : Permission, q : Permission] : span(I, K, e(p, ModeFwd(r, X, Y), Z)), span(K, J, e(q, Y, Z)) |- span(I, J, e(p, X, Z))
    rule substitute_left[e : ModalDir, p : Permission, r : Permission, q : Permission] : span(I, K, e(q, Y, Z)), span(K, J, e(p, ModeBwd(r, X, Y), Z)) |- span(I, J, e(p, X, Z))
    rules substitute_right[e in {ModeFwd}, p in {Harmonic, Free}, r in {Harmonic, Free}, q in {Harmonic, Free}], substitute_left[e in {ModeBwd}, p in {Harmonic, Free}, r in {Harmonic, Free}, q in {Harmonic, Free}]
    rules substitute_right[e in {ModeBwd}, p in {Crossed, Free}, r in {Crossed, Free}, q in {Crossed, Free}], substitute_left[e in {ModeFwd}, p in {Crossed, Free}, r in {Crossed, Free}, q in {Crossed, Free}]
```

## D and type raising

In the D rules of [Hoyt and Baldridge (2008, §3.4, (26)–(27))](https://aclanthology.org/P08-1038/),
the direction of the secondary slash matters twice:

$$\frac{X/_{p}(Y|_{r} Z) \qquad Y|_{q} W}{X|_{a}(W|_{b} Z)}$$

We compare the direction of the secondary slash with the direction of (i)
the primary's outer slash, which determines whether the outer mode $a$ of
the result is harmonic or crossed; and (ii) the slash embedded in the
primary's argument, which determines the embedded mode $b$ in the same way.
The primary's two slashes may specialize independently, so we require
$a \in \mathcal{L}(p)$ and $b \in \mathcal{L}(r)$. The secondary slash takes
part in both comparisons, so we require $a, b \in \mathcal{L}(q)$. If one
comparison is harmonic and the other crossed, only a free secondary slash
licenses the step.

A lexical entry of the form `LiftRight(p, X, T)` or `LiftLeft(p, X, T)`
specifies which way to raise `X` and to which target `T`. Both slashes
introduced by raising bear the mode `p`, as in
[Baldridge and Kruijff (2003, §4)](https://doi.org/10.3115/1067807.1067836):

$$\frac{X}{T/_{p}(T\backslash_{p} X)}\ {>}\mathbf{T} \qquad\qquad \frac{X}{T\backslash_{p}(T/_{p} X)}\ {<}\mathbf{T}$$

```qvr
#! The two slashes of the primary may specialize independently. Whenever p
#! and r require different permissions, the secondary must admit both, so q
#! must be Free.
export deduction signature ModalDistribution
    extends ModalApplication
    rule forward_d[i : ModalDir, e : ModalDir, p : Permission, r : Permission, q : Permission, a : Permission, b : Permission] : span(I, K, ModeFwd(p, X, i(r, Y, Z))), span(K, J, e(q, Y, W)) |- span(I, J, e(a, X, i(b, W, Z)))
    rule backward_d[i : ModalDir, e : ModalDir, p : Permission, r : Permission, q : Permission, a : Permission, b : Permission] : span(I, K, e(q, Y, W)), span(K, J, ModeBwd(p, X, i(r, Y, Z))) |- span(I, J, e(a, X, i(b, W, Z)))
    rules forward_d[a in {Harmonic, Crossed}, b in {Harmonic, Crossed}] where (e == ModeFwd) == (a == Harmonic) && (i == e) == (b == Harmonic) && (p == Free || p == a) && (r == Free || r == b) && (q == Free || (q == a && q == b))
    rules backward_d[a in {Harmonic, Crossed}, b in {Harmonic, Crossed}] where (e == ModeBwd) == (a == Harmonic) && (i == e) == (b == Harmonic) && (p == Free || p == a) && (r == Free || r == b) && (q == Free || (q == a && q == b))

export deduction signature ModalRaising
    extends ModalApplication
    atoms LiftRight, LiftLeft
    rule lift_right[p : Permission] : span(I, J, LiftRight(p, X, T)) |- span(I, J, ModeFwd(p, T, ModeBwd(p, T, X)))
    rule lift_left[p : Permission] : span(I, J, LiftLeft(p, X, T)) |- span(I, J, ModeBwd(p, T, ModeFwd(p, T, X)))
    rules lift_right[p in Permission], lift_left[p in Permission]
```

## Testing a single pair of modes

In a reified category, the mode names `"*"`, `"diamond"`, `"cross"`, and
`"."` represent `Star`, `Harmonic`, `Crossed`, and `Free`, respectively. The
unmarked calculus uses plain slashes throughout.

`licenses` computes membership in $\mathcal{L}$, treating a plain slash as
licensing every rule, and `result_mode` implements the condition
$k \in \mathcal{L}(p) \cap \mathcal{L}(q)$ for a single pair. It requires
the two participating slashes to be both plain or both marked, and it
returns the mode of the rule when they admit the step. A grammar with
additional restrictions on other slashes must enforce those restrictions
separately.

```qvr example
let free = C.Restricted(".")
expect result_mode(free, C.Restricted("*"), false) == D.None
expect result_mode(free, free, true) == D.Some(C.Restricted("cross"))
```

```qvr
#! Recognize the four mode names and C.Plain, which belongs to the unmarked
#! calculus. An unrecognized name fails this check.
export define known(mode : C.Mode) : Bool !{} =
    case mode
        C.Plain =>
            return true
        C.Restricted(m) =>
            return m == "*" || m == "diamond" || m == "cross" || m == "."

export define licenses(mode : C.Mode, crossed : Bool) : Bool !{} =
    case mode
        C.Plain =>
            return true
        C.Restricted(m) =>
            return m == "." || (m == "diamond" && not crossed) || (m == "cross" && crossed)

#! The structural rule determines the mode of the result. Its two input
#! slashes must either both be plain or both bear modes compatible with the
#! rule.
export define result_mode(primary : C.Mode, secondary : C.Mode, crossed : Bool) : D.Option[C.Mode] !{} =
    case (primary, secondary)
        (C.Plain, C.Plain) =>
            return D.Some(C.Plain)
        (C.Restricted(_), C.Restricted(_)) =>
            let first <- licenses(primary, crossed)
            let second <- licenses(secondary, crossed)
            if first && second then
                if crossed then
                    return D.Some(C.Restricted("cross"))
                else
                    return D.Some(C.Restricted("diamond"))
            else
                return D.None
        _ =>
            return D.None
```

For derivations in which a slash also prefers a direction or can become
inert, see the [O-CCG signatures](openccg.qvr.md). The
[conformance tests](examples/conformance.qvr.md#retaining-the-outer-mode)
check the category operations against the rules stated here.

## References

- Baldridge, J., & Kruijff, G.-J. M. (2003). Multi-modal combinatory categorial grammar. *10th Conference of the European Chapter of the Association for Computational Linguistics*, 211–218. [doi:10.3115/1067807.1067836](https://doi.org/10.3115/1067807.1067836)
- Hoyt, F., & Baldridge, J. (2008). A logical basis for the D combinator and normal form in CCG. *Proceedings of ACL-08: HLT*, 326–334. [aclanthology.org/P08-1038](https://aclanthology.org/P08-1038/)
- Kuhlmann, M., Koller, A., & Satta, G. (2010). The importance of rule restrictions in CCG. *Proceedings of the 48th Annual Meeting of the Association for Computational Linguistics*, 534–543. [aclanthology.org/P10-1055](https://aclanthology.org/P10-1055/)
