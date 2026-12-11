# Composing over a variable number of slashes

For a composition of degree *n*, [Eisner (1996), §2,
(4)](https://aclanthology.org/P96-1011/) allows each of the *n* transferred
slashes to point in either direction. The [finite schemata](../ccg.qvr.md)
instantiate these choices in advance. Here we determine the degree in the
course of combining two constituents, so that a grammar can admit arbitrarily
many transferred arguments, subject to the chart depth available for
representing categories and intermediate items.

The termination check treats the unary steps that remove and restore
arguments as potential cycles. The [counting
grammars](examples/deeper.qvr.md) thus specify `tolerance=0.0`.

## Separating intermediate items from constituents

As the chart removes arguments from a category, it puts each argument and its
slash on a stack. Restoring an argument removes one entry from that stack.
Since the result becomes a `span` only once the category is complete, a
coordinator or a grammar-specific rule over `span` cannot take a partially
reconstructed category as a constituent.

```qvr
import categorial as C
import ccg.modal as M

export deduction signature Stack
    extends C.Categorial
    atoms Rebuild, Stop, Emit
    rule finish : Rebuild(I, J, X, Stop) |- span(I, J, X)

export deduction signature PlainStack
    extends Stack, C.Application
    rule pop[e : C.Dir] : Rebuild(I, J, X, e(A, W)) |- Rebuild(I, J, e(X, W), A)
    rules pop[e in {Fwd, Bwd}]

export deduction signature MarkedStack
    extends Stack, M.ModalApplication
    rule pop_marked[e : M.ModalDir] : Rebuild(I, J, X, e(P, A, W)) |- Rebuild(I, J, e(P, X, W), A)
    rules pop_marked[e in {ModeFwd, ModeBwd}]
```

## B in either direction

Beginning with the outermost slash, we remove arguments from the secondary
functor until the remaining category matches the one the primary functor
seeks. We then restore the arguments around the result of the primary,
preserving each argument's position and the direction of its slash.

Since the first step requires removing at least one argument, a match at
degree zero can arise only by application, which the chart inherits from the
base signature.

```qvr
export deduction signature RecursiveComposition
    extends PlainStack
    atoms Scan
    rule start[e : C.Dir] : span(I, J, e(Y, W)) |- Scan(I, J, Y, e(Stop, W))
    rule peel[e : C.Dir] : Scan(I, J, e(Y, W), A) |- Scan(I, J, Y, e(A, W))
    rule forward : span(I, K, Fwd(X, Y)), Scan(K, J, Y, A) |- Rebuild(I, J, X, A)
    rule backward : Scan(I, K, Y, A), span(K, J, Bwd(X, Y)) |- Rebuild(I, J, X, A)
    rules start[e in {Fwd, Bwd}], peel[e in {Fwd, Bwd}]
```

## Modal B

The last slash removed from the secondary category is the innermost of those
transferred to the result. We can thus check the permissions on the primary
slash and the slash at the top of the stack, as in [Kuhlmann, Koller and
Satta (2010), §4.1, Figure 4](https://aclanthology.org/P10-1055/),
independently of the directions and modes of the remaining slashes. A `Star`
on an outer slash, for instance, survives the composition unchanged.

```qvr
export deduction signature RecursiveModalComposition
    extends MarkedStack
    atoms MarkedScan
    rule start_marked[e : M.ModalDir] : span(I, J, e(P, Y, W)) |- MarkedScan(I, J, Y, e(P, Stop, W))
    rule peel_marked[e : M.ModalDir] : MarkedScan(I, J, e(P, Y, W), A) |- MarkedScan(I, J, Y, e(P, A, W))
    rules start_marked[e in {ModeFwd, ModeBwd}], peel_marked[e in {ModeFwd, ModeBwd}]
    rule forward_marked[e : M.ModalDir, p : M.Permission, q : M.Permission, r : M.Permission] : span(I, K, ModeFwd(p, X, Y)), MarkedScan(K, J, Y, e(q, A, Z)) |- Rebuild(I, J, e(r, X, Z), A)
    rule backward_marked[e : M.ModalDir, p : M.Permission, q : M.Permission, r : M.Permission] : MarkedScan(I, K, Y, e(q, A, Z)), span(K, J, ModeBwd(p, X, Y)) |- Rebuild(I, J, e(r, X, Z), A)
    rules forward_marked[e in {ModeFwd}, p in {Harmonic, Free}, q in {Harmonic, Free}, r in {Harmonic}], backward_marked[e in {ModeBwd}, p in {Harmonic, Free}, q in {Harmonic, Free}, r in {Harmonic}]
    rules forward_marked[e in {ModeBwd}, p in {Crossed, Free}, q in {Crossed, Free}, r in {Crossed}], backward_marked[e in {ModeFwd}, p in {Crossed, Free}, q in {Crossed, Free}, r in {Crossed}]
```

## Iterating the lift inside D

In [Hoyt and Baldridge (2008), §4.2,
(41)](https://aclanthology.org/P08-1038/), lifting the secondary functor
`Y/W` gives `(Y/Z)/(W/Z)`. Applying the same operation to a further argument
`V` gives `((Y/Z)/V)/((W/Z)/V)`. In this iteration, the number of lifts
counts the arguments transferred *within* the argument of the primary
functor. The secondary functor still contributes a single slash.

For instance, combining `X/((Y/Z)\V)` with `Y/W` gives `X/((W/Z)\V)`, with
the interpretation `λh. f (λv z. g (h v z))`. The chart records the outer
slash of the result in `Emit` until it has reconstructed the embedded
argument. Requiring at least one entry on the stack rules out degree zero.

```qvr
export deduction signature LiftedDistribution
    extends PlainStack
    atoms Seek
    rule seek_right[e : C.Dir, i : C.Dir] : span(I, K, Fwd(X, i(U, Z))), span(K, J, e(Y, W)) |- Seek(I, J, U, Y, W, i(Emit(e(X, Stop)), Z))
    rule seek_left[e : C.Dir, i : C.Dir] : span(I, K, e(Y, W)), span(K, J, Bwd(X, i(U, Z))) |- Seek(I, J, U, Y, W, i(Emit(e(X, Stop)), Z))
    rule descend[i : C.Dir] : Seek(I, J, i(U, Z), Y, W, A) |- Seek(I, J, U, Y, W, i(A, Z))
    rule found : Seek(I, J, Y, Y, W, A) |- Rebuild(I, J, W, A)
    rule emit[e : C.Dir] : Rebuild(I, J, W, Emit(e(X, Stop))) |- span(I, J, e(X, W))
    rules seek_right[e in {Fwd, Bwd}], seek_left[e in {Fwd, Bwd}], descend[i in {Fwd, Bwd}], emit[e in {Fwd, Bwd}]
```

To generalize the single-argument schemata in (26)–(27), we stipulate that
the secondary slash must license each lift. We compare its direction first
with that of the outer primary slash and then with that of each embedded
slash. A sequence containing both harmonic and crossed steps thus requires a
free secondary slash.

```qvr
export deduction signature LiftedModalDistribution
    extends MarkedStack
    atoms MarkedSeek
    rule seek_forward[e : M.ModalDir, p : M.Permission, q : M.Permission, r : M.Permission] : span(I, K, ModeFwd(p, X, U)), span(K, J, e(q, Y, W)) |- MarkedSeek(I, J, U, e(q, Y, W), Emit(e(r, X, Stop)))
    rule seek_backward[e : M.ModalDir, p : M.Permission, q : M.Permission, r : M.Permission] : span(I, K, e(q, Y, W)), span(K, J, ModeBwd(p, X, U)) |- MarkedSeek(I, J, U, e(q, Y, W), Emit(e(r, X, Stop)))
    rules seek_forward[e in {ModeFwd}, p in {Harmonic, Free}, q in {Harmonic, Free}, r in {Harmonic}], seek_backward[e in {ModeBwd}, p in {Harmonic, Free}, q in {Harmonic, Free}, r in {Harmonic}]
    rules seek_forward[e in {ModeBwd}, p in {Crossed, Free}, q in {Crossed, Free}, r in {Crossed}], seek_backward[e in {ModeFwd}, p in {Crossed, Free}, q in {Crossed, Free}, r in {Crossed}]
    rule descend_marked[i : M.ModalDir, e : M.ModalDir, p : M.Permission, q : M.Permission, r : M.Permission] : MarkedSeek(I, J, i(p, U, Z), e(q, Y, W), A) |- MarkedSeek(I, J, U, e(q, Y, W), i(r, A, Z))
    rules descend_marked[p in {Harmonic, Free}, q in {Harmonic, Free}, r in {Harmonic}] where i == e, descend_marked[p in {Crossed, Free}, q in {Crossed, Free}, r in {Crossed}] where i != e
    rule found_marked[i : M.ModalDir, e : M.ModalDir] : MarkedSeek(I, J, Y, e(P, Y, W), i(Q, A, Z)) |- Rebuild(I, J, W, i(Q, A, Z))
    rule emit_marked[e : M.ModalDir] : Rebuild(I, J, W, Emit(e(P, X, Stop))) |- span(I, J, e(P, X, W))
    rules found_marked[i in {ModeFwd, ModeBwd}], emit_marked[e in {ModeFwd, ModeBwd}]
```
