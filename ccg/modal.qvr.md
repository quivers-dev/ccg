# Slash modalities

The four slash types all admit application. `Harmonic` and `Crossed` also
admit the corresponding form of composition, while `Free` admits both and
`Star` restricts the functor to application.
[Baldridge and Kruijff (2003), §4](https://aclanthology.org/E03-1036/)

Composition requires the two participating slashes to license the same
rule. Thus even if the primary slash is free, `Star` on the participating
slash of the secondary functor blocks composition. When both slashes license
a rule, the resulting slash bears its mode. The [combinator tests](examples/combinators.qvr.md#testing-permissions-on-the-two-premises)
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

In composition of degree two, we check the innermost transferred slash and
preserve the direction and mode of the outer one. [Kuhlmann, Koller and Satta (2010), §4.1, Figure 4](https://aclanthology.org/P10-1055/)

The [category operations](rules.qvr.md) provide two other criteria for
classifying a composition whose transferred slashes point in different
directions.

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

The
[forward](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/grammar/ForwardSubstitution.java#L42-L54)
and
[backward](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/grammar/BackwardSubstitution.java#L42-L54)
substitution rules in OpenCCG require both functors to seek the shared
argument on the same side. The primary's inner slash determines which functor
comes first. If this slash points in the same direction as the two outer
slashes, all three must admit harmonic combination. Otherwise, all three must
admit crossed combination.

As can be seen in the [three checks and the copy of the argument
stack](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/grammar/AbstractSubstitutionRule.java#L65-L85),
the result retains the mode of the outer primary slash, even if that slash is
free.

We restrict OpenCCG's
[inventory](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/synsem/SlashMode.java#L245-L300)
here to four modes, assuming that the slashes are active and that the two
occurrences of the argument are syntactically identical. The [eight-mode
signature](openccg.qvr.md) allows a slash to specify a preferred direction
and an activity status. The comparison leaves aside variables over modes,
head selection, and logical forms.

```qvr
export deduction signature ModalSubstitution
    extends ModalApplication
    rule substitute_right[e : ModalDir, p : Permission, r : Permission, q : Permission] : span(I, K, e(p, ModeFwd(r, X, Y), Z)), span(K, J, e(q, Y, Z)) |- span(I, J, e(p, X, Z))
    rule substitute_left[e : ModalDir, p : Permission, r : Permission, q : Permission] : span(I, K, e(q, Y, Z)), span(K, J, e(p, ModeBwd(r, X, Y), Z)) |- span(I, J, e(p, X, Z))
    rules substitute_right[e in {ModeFwd}, p in {Harmonic, Free}, r in {Harmonic, Free}, q in {Harmonic, Free}], substitute_left[e in {ModeBwd}, p in {Harmonic, Free}, r in {Harmonic, Free}, q in {Harmonic, Free}]
    rules substitute_right[e in {ModeBwd}, p in {Crossed, Free}, r in {Crossed, Free}, q in {Crossed, Free}], substitute_left[e in {ModeFwd}, p in {Crossed, Free}, r in {Crossed, Free}, q in {Crossed, Free}]
```

## D and type raising

In the D rules of [Hoyt and Baldridge (2008), §3.4,
(26)–(27)](https://aclanthology.org/P08-1038/), the direction of the
secondary slash matters twice. We compare it with the direction of (i) the
primary's outer slash and (ii) the slash embedded in its argument. If one
comparison requires harmonic combination and the other requires crossed
combination, only a free secondary slash licenses the step.

A lexical entry of the form `LiftRight(p,X,T)` or `LiftLeft(p,X,T)` specifies
which way to raise `X` and to which target `T`. Both slashes introduced by
raising bear the mode `p`, as in [Baldridge and Kruijff (2003),
§4](https://aclanthology.org/E03-1036/).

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

In a reified category, `"*"`, `"diamond"`, `"cross"`, and `"."` represent
`Star`, `Harmonic`, `Crossed`, and `Free`, respectively. The unmarked
calculus uses plain slashes throughout. The local operation checks whether the two participating slashes are both
plain or both marked and admit the step. A grammar with additional
restrictions on other slashes must enforce those restrictions separately.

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
