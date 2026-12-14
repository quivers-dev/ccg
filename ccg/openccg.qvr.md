# Directional slash types and inertness

The [four slash modes](modal.qvr.md) state which rules a slash may take part
in. They do not state where the result of a crossed composition may go
next, and so a grammar that admits crossed composition for one word order
admits every order that repeated crossing can reach. The slash types of the
[OpenCCG](https://github.com/OpenCCG/openccg) system address this with two
further distinctions, which
[Kuhlmann, Koller, and Satta (2015, §4.1, Figures 14–15)](https://doi.org/10.1162/COLI_a_00219)
formalize as *O-CCG*. First, a slash can specify a preferred direction
independently of the side on which the functor takes its argument. Second,
a slash has an *activity*: only an active slash can be eliminated, though
composition can transfer an inert slash, and an expression whose category
contains one can itself serve as an argument.

This module provides O-CCG as chart signatures over eight modes and two
activity values, with application, composition at a bounded or unbounded
degree, and the substitution rules of the OpenCCG implementation. The
signatures are meant for checking particular derivations against the
published rules and against the implementation.

## Modes and activity

A slash is marked `Mark(s, p)`, where the status `s` is `Active` or `Inert`
and `p` is one of eight modes. The table gives the combinations licensed by
each mode. Four of the modes are those of the
[four-mode calculus](modal.qvr.md#the-four-modes), and the other four
license crossed composition and specify a preferred direction.

| Mode | Preferred direction | Application | Harmonic B | Crossed B |
| --- | --- | --- | --- | --- |
| `Star` | Either | Yes | No | No |
| `Harmonic` | Either | Yes | Yes | No |
| `Crossed` | Either | Yes | No | Yes |
| `Free` | Either | Yes | Yes | Yes |
| `CrossLeft` | Left | Yes | No | Yes |
| `CrossRight` | Right | Yes | No | Yes |
| `FreeLeft` | Left | Yes | Yes | Yes |
| `FreeRight` | Right | Yes | Yes | Yes |

We say that a slash *agrees* with its type if its mode prefers either
direction or prefers the direction in which the slash points, so that a
forward slash agrees with `CrossRight` and conflicts with `CrossLeft`.

## Application

Application requires an active slash on the functor and is otherwise
indifferent to the mode:

$$\frac{X/^{+}_{p} Y \qquad Y}{X} \qquad\qquad \frac{Y \qquad X\backslash^{+}_{p} Y}{X}$$

Consider `ModeFwd(Mark(Active, FreeLeft), X, Y)`. The functor seeks a `Y` on
its right, and its active slash allows it to apply to such a `Y`. The
preference for the left becomes relevant only when the functor undergoes
crossed composition.

```qvr
import ccg.modal as M

export index Mode = Star | Harmonic | Crossed | Free | CrossLeft | CrossRight | FreeLeft | FreeRight
export index Status = Active | Inert
export index Treatment = Same | Aligned | Conflict

export deduction signature Application
    extends M.Inventory
    atoms Mark, Active, Inert, CrossLeft, CrossRight, FreeLeft, FreeRight
    rule apply_right[p : Mode] : span(I, K, ModeFwd(Mark(Active, p), X, Y)), span(K, J, Y) |- span(I, J, X)
    rule apply_left[p : Mode] : span(I, K, Y), span(K, J, ModeBwd(Mark(Active, p), X, Y)) |- span(I, J, X)
    rules apply_right[p in Mode], apply_left[p in Mode]
```

## Composition

For a composition of degree $n$ to be possible, the primary slash must be
active, the outermost $n$ slashes of the secondary category must point in
the same direction, and each of the $n + 1$ slashes must license the rule.
In the four-mode calculus, by contrast, only the innermost transferred slash
determines which rule applies, and the remaining slashes can point in either
direction.

The status of the transferred slashes in the result depends on the kind of
composition. Let $s_1, \ldots, s_n$ be their statuses in the secondary
premise and $s'_1, \ldots, s'_n$ their statuses in the result. In a
harmonic composition, each slash keeps its status, $s'_k = s_k$. In a
crossed composition, each slash keeps its status if the primary slash and
all $n$ transferred slashes agree with their types, and otherwise

$$s'_1 = \cdots = s'_n = {-}.$$

A single mismatch thus makes the entire sequence of transferred slashes
inert, and a constituent whose outermost slash is inert can neither apply
nor serve as the primary premise of a composition. In both cases the
transferred slashes keep their modes.

The chart implements the condition with three *treatments*. We can
determine whether composition is harmonic (`Same`) or crossed as soon as we
know the direction of the outermost secondary slash. In the crossed case,
the chart records `Aligned` as long as all the slashes examined so far agree
with their types and `Conflict` once one of them does not. A mismatch on
the primary slash alone suffices to begin in `Conflict`.

The `Inspect` item records the treatment along with the category the
primary requires and the arguments already examined. An `End` in each stack
entry marks where the result category will be inserted when the
corresponding argument is restored. Since a mismatch on the last slash
examined affects the status of the first, the chart finishes inspecting the
arguments before it restores any of them. `retain` restores a slash with its
original mark under `Same` and `Aligned`, and `deactivate` restores it as
inert under `Conflict`.

```qvr
export deduction signature Schema
    extends Application
    atoms Same, Aligned, Conflict, Inspect, Restore, Cell, End
    rule begin_right[e : M.ModalDir, p : Mode, f : Treatment] : span(I, K, ModeFwd(Mark(Active, p), X, Y)), span(K, J, e(Q, B, Z)) |- Inspect(I, J, X, e(f, End, Y), e(Q, B, Z))
    rule begin_left[e : M.ModalDir, p : Mode, f : Treatment] : span(I, K, e(Q, B, Z)), span(K, J, ModeBwd(Mark(Active, p), X, Y)) |- Inspect(I, J, X, e(f, End, Y), e(Q, B, Z))
    rules begin_right[e in {ModeFwd}, p in {Harmonic, Free, FreeLeft, FreeRight}, f in {Same}], begin_left[e in {ModeBwd}, p in {Harmonic, Free, FreeLeft, FreeRight}, f in {Same}]
    rules begin_right[e in {ModeBwd}, p in {Crossed, Free, CrossRight, FreeRight}, f in {Aligned}], begin_left[e in {ModeFwd}, p in {Crossed, Free, CrossLeft, FreeLeft}, f in {Aligned}]
    rules begin_right[e in {ModeBwd}, p in {CrossLeft, FreeLeft}, f in {Conflict}], begin_left[e in {ModeFwd}, p in {CrossRight, FreeRight}, f in {Conflict}]
    rule inspect[e : M.ModalDir, q : Mode, s : Status, f : Treatment, g : Treatment] : Inspect(I, J, X, e(f, A, Y), e(Mark(s, q), B, Z)) |- Inspect(I, J, X, e(g, Cell(A, e(Mark(s, q), End, Z)), Y), B)
    rules inspect[q in {Harmonic, Free, FreeLeft, FreeRight}, f in {Same}, g in {Same}]
    rules inspect[q in {Crossed, Free, CrossLeft, CrossRight, FreeLeft, FreeRight}, f in {Aligned, Conflict}, g in {Aligned, Conflict}] where (g == Conflict) == (f == Conflict || (e == ModeFwd && (q == CrossLeft || q == FreeLeft)) || (e == ModeBwd && (q == CrossRight || q == FreeRight)))
    rule transfer[n : Nat, e : M.ModalDir] : Inspect(I, J, X, e(F, End |Cell W ... n, Y), Y) |- Restore(I, J, X, F, End |Cell W ... n)
    rule retain[e : M.ModalDir, f : Treatment] : Restore(I, J, X, f, Cell(A, e(P, End, Z))) |- Restore(I, J, e(P, X, Z), f, A)
    rule deactivate[e : M.ModalDir] : Restore(I, J, X, Conflict, Cell(A, e(Mark(P, Q), End, Z))) |- Restore(I, J, e(Mark(Inert, Q), X, Z), Conflict, A)
    rules retain[f in {Same, Aligned}], deactivate[e in {ModeFwd, ModeBwd}]
    rule finish : Restore(I, J, X, F, End) |- span(I, J, X)
```

In the [directional examples](examples/directional.qvr.md), removing the
mismatched slash changes the activity of the other slash in the result, even
though that slash agrees with its own type
([Kuhlmann, Koller, & Satta, 2015, Example 11](https://doi.org/10.1162/COLI_a_00219)).

## Choosing a degree bound

A grammar restricted to application extends `Application`. For a maximum
degree $k$ between one and three, extend `Composition[n <= k]`. To set a
different finite bound, extend `Schema` and instantiate `transfer` with
`rules transfer[n <= k] where n > 0`. Excluding degree zero from `transfer`
avoids a second derivation of each application.

A grammar extending `Unbounded` can compose at any degree, as discussed in
§4.4 of the paper, though the chart depth still limits the size of
intermediate items. Only the initial combination of adjacent spans increases
the length of a constituent. Each subsequent unary step consumes a slash or
a stack cell, so a counting grammar can set `tolerance=0.0` for these steps,
as with the [recursive rules](spines.qvr.md#b-in-either-direction) for plain
slashes.

```qvr
export deduction signature Composition
    extends Schema
    rules transfer[n <= 3] where n > 0

export deduction signature Unbounded
    extends Schema
    rule any_degree[e : M.ModalDir] : Inspect(I, J, X, e(F, Cell(A, W), Y), Y) |- Restore(I, J, X, F, Cell(A, W))
    rules any_degree[e in {ModeFwd, ModeBwd}]
```

## Substitution in the OpenCCG implementation

O-CCG as published has no substitution rule. To allow substitution in
addition to the combinations it considers, extend `Substitution`, which
follows the [OpenCCG substitution
implementation](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/grammar/AbstractSubstitutionRule.java#L65-L85).
There, only the inner primary slash has to be active. Either slash taking
the shared argument may be inert, and the result retains both the status and
the mode of the primary's outer slash:

$$\frac{(X/^{+}_{r} Y)|^{s}_{p} Z \qquad Y|^{t}_{q} Z}{X|^{s}_{p} Z}$$

with the backward counterpart as in the
[four-mode rule](modal.qvr.md#modal-substitution), and with all three modes
required to license harmonic or crossed combination as the directions
dictate.

One might expect `CrossLeft` and `CrossRight` to behave alike in crossed
substitution, since both license crossed composition in the published table.
But in the [pinned mode
matcher](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/synsem/SlashMode.java#L245-L300),
the branch for `PermutativeLeft` accepts `APLeft` and rejects `Permutative`
when [the lexical mode is checked against the rule
mode](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/synsem/BasicArg.java#L74-L76).
For crossed substitution we use the implementation's conditions, which admit
`CrossRight` and exclude `CrossLeft`. For crossed composition both modes
license the combination, as in the published table. The
[substitution examples](examples/opensubstitution.qvr.md) vary mode and
activity independently.

For either premise, `Eligible` records the combinations licensed by the
outer slash along with its original marking. Once `RightS` or `LeftS` has
checked the active inner slash of the primary, the final step matches the
two occurrences of the shared argument and restores the primary's marking.

```qvr
export deduction signature Substitution
    extends Application
    atoms Eligible, RightS, LeftS
    rule classify[e : M.ModalDir, p : Mode, s : Status, k : M.Permission] : span(I, J, e(Mark(s, p), Y, Z)) |- Eligible(I, J, e(k, Y, Z), Mark(s, p))
    rules classify[p in {Harmonic, Free, FreeLeft, FreeRight}, k in {Harmonic}], classify[p in {Crossed, CrossRight, Free, FreeLeft, FreeRight}, k in {Crossed}]
    rule inner_right[e : M.ModalDir, p : Mode, k : M.Permission] : Eligible(I, J, e(k, ModeFwd(Mark(Active, p), X, Y), Z), Q) |- RightS(I, J, e(k, Y, Z), e(Q, X, Z))
    rule inner_left[e : M.ModalDir, p : Mode, k : M.Permission] : Eligible(I, J, e(k, ModeBwd(Mark(Active, p), X, Y), Z), Q) |- LeftS(I, J, e(k, Y, Z), e(Q, X, Z))
    rules inner_right[e in {ModeFwd}, p in {Harmonic, Free, FreeLeft, FreeRight}, k in {Harmonic}], inner_left[e in {ModeBwd}, p in {Harmonic, Free, FreeLeft, FreeRight}, k in {Harmonic}]
    rules inner_right[e in {ModeBwd}, p in {Crossed, CrossRight, Free, FreeLeft, FreeRight}, k in {Crossed}], inner_left[e in {ModeFwd}, p in {Crossed, CrossRight, Free, FreeLeft, FreeRight}, k in {Crossed}]
    rule right_s : RightS(I, K, U, X), Eligible(K, J, U, Q) |- span(I, J, X)
    rule left_s : Eligible(I, K, U, Q), LeftS(K, J, U, X) |- span(I, J, X)
```

The [independent checks](../checks/test_ccg_formalisms.py) compare these
signatures at several degree bounds from Python, and the
[four-mode signatures](modal.qvr.md) give the corresponding rules without
preference or activity.

## References

- Kuhlmann, M., Koller, A., & Satta, G. (2015). Lexicalization and generative power in CCG. *Computational Linguistics*, 41(2), 215–247. [doi:10.1162/COLI_a_00219](https://doi.org/10.1162/COLI_a_00219)
