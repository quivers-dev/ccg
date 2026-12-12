# Operations on categories

In combining `X/Y` with `(Y/Z)\W`, the slash taking `Z` points in the same
direction as the primary slash, while the slash taking `W` points in the
opposite direction. The classification of this step depends on which
transferred slashes we consider. [Kuhlmann, Koller and Satta (2010), §4.3](https://aclanthology.org/P10-1055/)

`Innermost` classifies the step as harmonic because the slash taking `Z` agrees
with the primary slash. `AnyOpposite` classifies it as crossed because the
slash taking `W` points the other way. `Uniform` requires the transferred
slashes to share a direction, so it excludes the step. [Category tests for all three policies](examples/conformance.qvr.md#three-readings-of-a-mixed-spine)

```qvr
# The operations on categories can be checked independently of the meanings
# assigned to the premises.
import categorial as C
import ccg.modal as M
import std.data as D

#! A grammar specifies which of the transferred slashes determine whether
#! composition is harmonic or crossed.
export family Spine : Type deriving (Eq, Show)
    constructor Uniform : Spine
    constructor Innermost : Spine
    constructor AnyOpposite : Spine

export family Crossing : Type deriving (Eq, Show)
    constructor Both : Crossing
    constructor HarmonicOnly : Crossing
    constructor CrossedOnly : Crossing

define accepts(choice : Crossing, crossed : Bool) : Bool !{} =
    case choice
        Both =>
            return true
        HarmonicOnly =>
            return not crossed
        CrossedOnly =>
            return crossed

define profile(c : C.Category) : C.Category * Int !{} =
    let parts <- C.unslash(c)
    case parts
        D.None =>
            return (c, 0)
        D.Some((_, _, result, _)) =>
            let inner <- profile(result)
            return (inner[0], inner[1] + 1)

#! Following the result of each slash gives the target of the functor.
#! A rule can restrict which targets it admits.
export define target(c : C.Category) : C.Category !{} =
    let p <- profile(c)
    return p[0]

#! Each argument contributes one to the arity of the functor, regardless of
#! how many arguments it takes in turn.
export define arity(c : C.Category) : Int !{} =
    let p <- profile(c)
    return p[1]
```

## Composition

To test a composition of degree `n`, we remove the outermost `n` arguments of
the secondary functor and check that what remains agrees with the category
sought by the primary. Restoring those arguments to the primary's result
preserves their order and the modes of the outer slashes. The
[chart](../ccg.qvr.md#mixed-directions) instantiates mixed combinations
through degree three. The category operation takes the degree as an argument.

```qvr
#! In B^n, the innermost transferred slash participates in the mode check and
#! each remaining slash retains its original mode. At degree zero, B^n
#! reduces to application.
export define compose(d : C.Direction, n : Int, spine : Spine, choice : Crossing, primary : C.Category, secondary : C.Category) : D.Option[C.Category] !{} =
    let parts <- C.unslash(primary)
    case parts
        D.Some((side, mode, x, y)) =>
            let oriented <- C.Direction.eq(side, d)
            if not oriented || n < 0 then
                return D.None
            else
                if n == 0 then
                    let allowed <- M.known(mode)
                    let matches <- C.matches(y, secondary)
                    if allowed && matches then
                        return D.Some(x)
                    else
                        return D.None
                else
                    let out <- transfer(d, mode, x, y, secondary, n, spine, choice, false, false)
                    return out
        D.None =>
            return D.None
where
    define transfer(direction : C.Direction, p : C.Mode, x : C.Category, y : C.Category, c : C.Category, remaining : Int, strategy : Spine, allow : Crossing, parallel : Bool, opposite : Bool) : D.Option[C.Category] !{} =
        let parts <- C.unslash(c)
        case parts
            D.None =>
                return D.None
            D.Some((e, q, base, z)) =>
                let same <- C.Direction.eq(direction, e)
                let aligned = parallel || same
                let reversed = opposite || not same
                if remaining > 1 then
                    let result <- transfer(direction, p, x, y, base, remaining - 1, strategy, allow, aligned, reversed)
                    case result
                        D.Some(inner) =>
                            let out <- C.slash(e, q, inner, z)
                            return D.Some(out)
                        D.None =>
                            return D.None
                else
                    let uniform <- Spine.eq(strategy, Uniform)
                    let any <- Spine.eq(strategy, AnyOpposite)
                    let crossing = not same || (any && reversed)
                    let permitted <- accepts(allow, crossing)
                    let matches <- C.matches(y, base)
                    if (uniform && aligned && reversed) || not permitted || not matches then
                        return D.None
                    else
                        let admitted <- M.result_mode(p, q, crossing)
                        case admitted
                            D.Some(m) =>
                                let out <- C.slash(e, m, x, z)
                                return D.Some(out)
                            D.None =>
                                return D.None
```

## S and D

In S, the two occurrences of a shared argument can differ in how fully they
specify its features. As long as the two specifications are compatible, the
result bears their unification. In the [modal variant](modal.qvr.md), all
three slashes must license substitution, and the result retains the mode of
the primary's outer slash.

In D, the direction of the embedded slash in the result comes from the
argument of the primary functor. To check the restrictions on S and D, the
[category tests](examples/conformance.qvr.md#sharing-and-embedding) change a
single direction or mode while keeping the other parts of the premises fixed.

```qvr
#! Both occurrences of the shared argument must unify, and the slashes taking
#! them must point in the same direction.
export define substitute(d : C.Direction, choice : Crossing, primary : C.Category, secondary : C.Category) : D.Option[C.Category] !{} =
    let f <- C.unslash(primary)
    let g <- C.unslash(secondary)
    case (f, g)
        (D.Some((e, p, xy, z)), D.Some((other, q, y, w))) =>
            let inner <- C.unslash(xy)
            let same <- C.Direction.eq(e, other)
            let harmonic <- C.Direction.eq(d, e)
            let permitted <- accepts(choice, not harmonic)
            let shared <- C.unify(z, w)
            case (inner, shared)
                (D.Some((side, r, x, arg)), D.Some(u)) =>
                    let oriented <- C.Direction.eq(side, d)
                    let matches <- C.matches(arg, y)
                    let outer <- M.result_mode(p, q, not harmonic)
                    let inside <- M.result_mode(p, r, not harmonic)
                    case (outer, inside)
                        (D.Some(_), D.Some(_)) if permitted && same && oriented && matches =>
                            let out <- C.slash(e, p, x, u)
                            return D.Some(out)
                        _ =>
                            return D.None
                _ =>
                    return D.None
        _ =>
            return D.None

#! In combining X|(Y|Z) with Y|W, D derives X|(W|Z). The outer slash takes
#! its direction from Y|W and the embedded slash from Y|Z. If the two steps
#! require different permissions, the secondary slash must admit both.
export define distribute(d : C.Direction, primary : C.Category, secondary : C.Category) : D.Option[C.Category] !{} =
    lifted(d, 1, primary, secondary)

#! Lift over n slashes in the primary's argument, checking the corresponding
#! permission on the secondary slash at each step.
export define lifted(d : C.Direction, n : Int, primary : C.Category, secondary : C.Category) : D.Option[C.Category] !{} =
    let f <- C.unslash(primary)
    let g <- C.unslash(secondary)
    case (f, g)
        (D.Some((side, p, x, yz)), D.Some((e, q, y, w))) if n > 0 =>
            let oriented <- C.Direction.eq(side, d)
            let same <- C.Direction.eq(d, e)
            let mode <- M.result_mode(p, q, not same)
            case mode
                D.Some(m) if oriented =>
                    let inner <- replace(n, yz, e, q, y, w)
                    case inner
                        D.Some(wz) =>
                            let out <- C.slash(e, m, x, wz)
                            return D.Some(out)
                        D.None =>
                            return D.None
                _ =>
                    return D.None
        _ =>
            return D.None
where
    define replace(k : Int, source : C.Category, direction : C.Direction, secondary_mode : C.Mode, old : C.Category, new : C.Category) : D.Option[C.Category] !{} =
        if k == 0 then
            let compatible <- C.matches(source, old)
            if compatible then
                return D.Some(new)
            else
                return D.None
        else
            let inner <- C.unslash(source)
            case inner
                D.Some((i, r, arg, z)) =>
                    let aligned <- C.Direction.eq(i, direction)
                    let mode <- M.result_mode(r, secondary_mode, not aligned)
                    case mode
                        D.Some(result_mode) =>
                            let rest <- replace(k - 1, arg, direction, secondary_mode, old, new)
                            case rest
                                D.Some(base) =>
                                    let out <- C.slash(i, result_mode, base, z)
                                    return D.Some(out)
                                D.None =>
                                    return D.None
                        D.None =>
                            return D.None
                D.None =>
                    return D.None
```

## Type raising

To raise a category, specify the target, the mode of the two new slashes, and
the direction of the outer one. If the grammar bounds the number of arguments
a target can take, `arity` counts each argument once, even when the argument
is itself a functor.

```qvr example
let s = C.Atom("S")
let x = C.Atom("NP")
expect arity(C.Over(s, C.Under(s, x))) == 1
expect raise_to(C.Right, C.Plain, x, s) == D.Some(C.Over(s, C.Under(s, x)))
```

```qvr
#! Give both slashes introduced by type raising the specified mode.
export define raise_to(d : C.Direction, mode : C.Mode, x : C.Category, t : C.Category) : D.Option[C.Category] !{} =
    let known <- M.known(mode)
    if known then
        case d
            C.Right =>
                let inner <- C.slash(C.Left, mode, t, x)
                let out <- C.slash(C.Right, mode, t, inner)
                return D.Some(out)
            C.Left =>
                let inner <- C.slash(C.Right, mode, t, x)
                let out <- C.slash(C.Left, mode, t, inner)
                return D.Some(out)
    else
        return D.None
```
