# Directional slash types and inertness

In the version of **O-CCG** defined by [Kuhlmann, Koller and Satta
(2015), §4.1, Figures 14–15](https://aclanthology.org/J15-2002/), a slash
can specify a preferred direction independently of the side on which the
functor takes its argument. The table gives the combinations each mode
licenses. Of the six modes that license crossed composition, four also
specify a preference for one direction or the other.

Whether a slash can be eliminated depends further on its *activity*. Only
active slashes can be eliminated, though composition can transfer an inert
slash, and an expression whose category contains one can itself serve as an
argument.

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

## Application

Consider `ModeFwd(Mark(Active, FreeLeft), X, Y)`. The functor seeks a `Y` on
its right, and its active slash allows it to apply to such a `Y`. The
preference for the left becomes relevant when the functor undergoes crossed
composition.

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

For composition of degree *n* to be possible, the outermost *n* slashes of
the secondary category must point in the same direction and each must license
the rule. In the [four-mode calculus](modal.qvr.md), only the innermost
transferred slash determines which rule applies, allowing the remaining
slashes to point in either direction.

We can determine whether composition is harmonic (`Same`) or crossed as soon
as we know the direction `e` of the outermost secondary slash. In the crossed
case, we also need to know whether any slash points in a direction contrary
to its type. The chart records `Aligned` as long as all the slashes examined
so far agree with their types. A mismatch on the primary slash alone suffices
to begin in `Conflict`.

In `Inspect`, the slash with direction `e` groups this information with the
category the primary requires and the stack of arguments already examined.
Each entry on the stack contains an `End` marking where the result category
will go.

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

A mismatch on a single slash in crossed composition makes *all* transferred
slashes inert, including those examined before the mismatch. Thus the chart
must finish inspecting the arguments before it can restore the slashes. Each
slash retains its type, and any slash that was already inert remains so. The
[counterexample to prefix closure](examples/directional.qvr.md) turns on what
happens to a second slash whose own direction agrees with its type.

## Choosing a degree bound

A grammar restricted to application extends `Application`. For a maximum
degree `k` between one and three, extend `Composition[n <= k]`. To set a
different finite bound, extend `Schema` and instantiate `transfer` with
`rules transfer[n <= k] where n > 0`. Excluding degree zero from `transfer`
avoids a second derivation of each application.

A grammar extending `Unbounded` can compose at any degree, as discussed in
§4.4 of the paper, though the chart depth still limits the size of
intermediate items. Only the initial combination of adjacent spans increases
the length of a constituent. Each subsequent unary step consumes a slash or a
stack cell, so a counting grammar can set `tolerance=0.0` for these steps.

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

To allow substitution in addition to the combinations considered in O-CCG,
extend `Substitution`. In the [OpenCCG substitution
implementation](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/grammar/AbstractSubstitutionRule.java#L65-L85),
only the inner primary slash has to be active. Either slash taking the shared
argument may be inert, and the result retains both the status and the mode of
the primary's outer slash.

One might expect `CrossLeft` and `CrossRight` to behave alike in crossed S,
since both license crossed B in the published table. But in the [pinned mode
matcher](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/synsem/SlashMode.java#L245-L300),
the branch for `PermutativeLeft` accepts `APLeft` and rejects `Permutative`
when [the lexical mode is checked against the rule
mode](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/synsem/BasicArg.java#L74-L76).
We follow the implementation for crossed S, allowing `CrossRight` and
excluding `CrossLeft`, and the published table for crossed B.

For either premise, `Eligible` records the combinations licensed by the outer
slash along with its original marking. Once `RightS` or `LeftS` has checked
the active inner slash of the primary, the final step matches the two
occurrences of the shared argument and restores the primary's marking.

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
