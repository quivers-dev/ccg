# Composing across four mixed slashes

The last word, `check`, requires a functor with four arguments whose slashes
alternate in direction, $(((A/U)\backslash V)/U)\backslash V$. To derive
this category from `p`, of category $A/B$, and `g`, of category
$(((B/U)\backslash V)/U)\backslash V$, we need a composition of degree
four. We use the [recursive chart](../spines.qvr.md) because the
[finite schemata](../../ccg.qvr.md#mixed-directions) stop at degree three.

The chart checker treats the unary rules as potential cycles. Each
application of these rules, though, consumes either a slash on the secondary
functor or a stack entry, so we set the tolerance to zero and allow enough
iterations to remove and restore the four arguments. The tests also reverse
one slash in the selecting word, compose backward, and confirm that a
composition of degree one still has exactly one proof.

```qvr
import ccg.spines as R
import std.semiring

object Word : FinSet 16
object Count : Real 1

deduction signature Inventory
    extends R.PlainStack
    atoms A, B, U, V, T, a, b, c

lexicon Shared for Inventory
    "p" : Fwd(A, B) = a
    "left" : Bwd(A, B) = a
    "inner" : Fwd(A, Bwd(Fwd(B, U), V)) = a
    "rev" : Bwd(A, Bwd(Fwd(B, U), V)) = a
    "fun" : Fwd(B, T) = b
    "d" : Bwd(S, Fwd(A, Bwd(Fwd(T, U), V))) = c
    "zero" : Bwd(S, Fwd(A, T)) = c
    "g" : Bwd(Fwd(Bwd(Fwd(B, U), V), U), V) = b
    "check" : Bwd(S, Bwd(Fwd(Bwd(Fwd(A, U), V), U), V)) = c
    "wrong" : Bwd(S, Bwd(Bwd(Bwd(Fwd(A, U), V), U), V)) = c

deduction Deep[W = std.semiring.Counting] : Word -> Word [start=S, depth=16, tolerance=0.0]
    extends Inventory, R.RecursiveComposition
    lexicon Shared

program count : Word -> Count
    let chart = parse(Deep, sentence)
    score total = chart.goal_weight()
    return total

test "a four-argument mixed composition has a single proof" [numbers=float64, fuel=4000000] =
    expect count(sentence=["p", "g", "check"]) == 1 within 1e-9
    expect count(sentence=["p", "g", "wrong"]) == 0 within 1e-9
    expect count(sentence=["g", "left", "check"]) == 1 within 1e-9
    expect count(sentence=["p", "fun", "zero"]) == 1 within 1e-9
```

## Lifting D twice

The functor `inner` requires an argument of category $(B/U)\backslash V$.
Lifting twice changes the result of this embedded functor from $B$ to $T$,
yielding $(T/U)\backslash V$ with both arguments in their original
positions, as the [iterated rule](../spines.qvr.md#iterating-the-lift-inside-d)
specifies. Using the same lexicon with just the D rules and application also
lets us check that the degree-one composition above cannot be obtained by
treating D as a rule of degree zero.

```qvr
deduction Lift[W = std.semiring.Counting] : Word -> Word [start=S, depth=16, tolerance=0.0]
    extends Inventory, R.LiftedDistribution
    lexicon Shared

program lift : Word -> Count
    let chart = parse(Lift, sentence)
    score total = chart.goal_weight()
    return total

test "a primary argument with two slashes is lifted in either direction" [numbers=float64, fuel=4000000] =
    expect lift(sentence=["inner", "fun", "d"]) == 1 within 1e-9
    expect lift(sentence=["fun", "rev", "d"]) == 1 within 1e-9
    expect lift(sentence=["inner", "fun", "zero"]) == 0 within 1e-9
    expect lift(sentence=["p", "fun", "zero"]) == 0 within 1e-9
```

## Which slash licenses each step?

When `p` and `g` compose at degree three, the innermost slash changes from
free to harmonic, while the two outer slashes retain their stars. Replacing
the free innermost slash with a star, as in `g*`, blocks the composition. In
the D derivation, the two embedded slashes require different permissions.
Thus `fun` combines with `inner` because its free slash licenses both lifts,
as required by the [modal rules for D](../modal.qvr.md#d-and-type-raising),
and the harmonic and crossed variants `h` and `x` each fail one of them.

```qvr
deduction Marked[W = std.semiring.Counting] : Word -> Word [start=S, depth=16, tolerance=0.0]
    extends R.RecursiveModalComposition, R.LiftedModalDistribution
    atoms A, B, U, V, T, a, b, c
    lexicon
        "p" : ModeFwd(Free, A, B) = a
        "g" : ModeFwd(Star, ModeBwd(Star, ModeFwd(Free, B, U), V), U) = b
        "g*" : ModeFwd(Star, ModeBwd(Star, ModeFwd(Star, B, U), V), U) = b
        "screen" : ModeBwd(Star, S, ModeFwd(Star, ModeBwd(Star, ModeFwd(Harmonic, A, U), V), U)) = c
        "inner" : ModeFwd(Harmonic, A, ModeBwd(Crossed, ModeFwd(Harmonic, B, U), V)) = a
        "fun" : ModeFwd(Free, B, T) = b
        "h" : ModeFwd(Harmonic, B, T) = b
        "x" : ModeFwd(Crossed, B, T) = b
        "d" : ModeBwd(Star, S, ModeFwd(Harmonic, A, ModeBwd(Crossed, ModeFwd(Harmonic, T, U), V))) = c

program marked : Word -> Count
    let chart = parse(Marked, sentence)
    score total = chart.goal_weight()
    return total

test "only B ignores the two outer markings" [numbers=float64, fuel=4000000] =
    expect marked(sentence=["p", "g", "screen"]) == 1 within 1e-9
    expect marked(sentence=["p", "g*", "screen"]) == 0 within 1e-9
    expect marked(sentence=["inner", "fun", "d"]) == 1 within 1e-9
    expect marked(sentence=["inner", "h", "d"]) == 0 within 1e-9
    expect marked(sentence=["inner", "x", "d"]) == 0 within 1e-9
```

The [conformance tests](conformance.qvr.md#degree-and-arity) obtain the
degree-four category from the category operation directly.
