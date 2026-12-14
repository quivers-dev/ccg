# Composing over a variable number of slashes

In a composition of degree $n$, each of the $n$ transferred slashes can
point in either direction ([Eisner, 1996, §2, (4)](https://doi.org/10.3115/981863.981874)).
A chart rule with a fixed number of premises and a fixed pattern for each
can state only one degree and one assignment of directions at a time, so the
[finite schemata](../ccg.qvr.md#mixed-directions) instantiate the $2^n$
combinations for each $n$ up to three in advance. A grammar whose analyses
need a higher degree, as analyses of cross-serial dependencies with several
verbs may, would have to add a schema for each degree it uses.

This module instead determines the degree as it combines two constituents.
It decomposes a composition into unary steps that remove the arguments of
the secondary functor one at a time, a single binary step that matches what
remains against the category the primary seeks, and unary steps that
restore the arguments around the primary's result. The same decomposition
gives the [modal](modal.qvr.md) rule at any degree and an iterated form of
the D combinator.

## Separating intermediate items from constituents

As the chart removes arguments from a category, it puts each argument and
its slash on a stack $\alpha$, with the innermost removed slash on top.
Restoring an argument removes one entry from that stack. The restoration
uses two rules over items of the form `Rebuild(I, J, X, α)`:

$$\frac{\mathrm{Rebuild}(i, j, X, |_e W :: \alpha)}{\mathrm{Rebuild}(i, j, X|_e W, \alpha)}\ \text{pop} \qquad\qquad \frac{\mathrm{Rebuild}(i, j, X, \langle\rangle)}{[i, j, X]}\ \text{finish}$$

Since the result becomes a `span` only once the stack is empty, a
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
seeks:

$$\frac{[i, j, Y|_e W]}{\mathrm{Scan}(i, j, Y, \langle |_e W \rangle)}\ \text{start} \qquad\qquad \frac{\mathrm{Scan}(i, j, Y|_e W, \alpha)}{\mathrm{Scan}(i, j, Y, |_e W :: \alpha)}\ \text{peel}$$

$$\frac{[i, k, X/Y] \qquad \mathrm{Scan}(k, j, Y, \alpha)}{\mathrm{Rebuild}(i, j, X, \alpha)}\ \text{forward} \qquad\qquad \frac{\mathrm{Scan}(i, k, Y, \alpha) \qquad [k, j, X\backslash Y]}{\mathrm{Rebuild}(i, j, X, \alpha)}\ \text{backward}$$

We then restore the arguments around the result of the primary, which
preserves each argument's position and the direction of its slash. A
composition of degree $n$ thus takes $2n + 2$ inferences: one `start`,
$n - 1$ applications of `peel`, the binary step, $n$ applications of `pop`,
and `finish`.

Since `start` removes at least one argument, a match at degree zero can
arise only by application, which the chart inherits from the base signature.
Each composition thus has a single derivation in the chart, as the
[counting grammars](examples/deeper.qvr.md) confirm at degree four.

A potential worry is that a chart with unary rules over growing stacks need
not terminate. While the termination check does treat these rules as
potential cycles, each application consumes either a slash of the secondary
functor or a stack entry, and only the binary step extends a span. The
intermediate items over a span are thus bounded by the arity of the
categories over it, and the counting grammars can set `tolerance=0.0`. The
bound does not extend to a grammar whose other rules derive categories of
unbounded arity.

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
transferred to the result. In the
[four-mode calculus](modal.qvr.md#generalized-composition), the primary
slash and this innermost slash determine which rule applies, so the binary
step inspects the top of the stack:

$$\frac{[i, k, X/_{p} Y] \qquad \mathrm{Scan}(k, j, Y, |^{q}_e Z :: \alpha)}{\mathrm{Rebuild}(i, j, X|^{r}_e Z, \alpha)}$$

where $r$ is the harmonic mode if $e$ is forward and $p$ and $q$ both
license harmonic composition, and the crossed mode if $e$ is backward and
both license crossed composition. The slashes beneath the top of the stack
are restored with their modes unchanged. A `Star` on an outer slash, for
instance, survives composition, because that slash is transferred without
entering into the mode check
([Kuhlmann, Koller, & Satta, 2010, §4.1, Figure 4](https://aclanthology.org/P10-1055/)).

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

In [Hoyt and Baldridge (2008, §4.2, (41))](https://aclanthology.org/P08-1038/),
lifting the secondary functor $Y/W$ gives $(Y/Z)/(W/Z)$. Applying the same
operation to a further argument $V$ gives $((Y/Z)/V)/((W/Z)/V)$. In this
iteration, the number of lifts counts the arguments transferred *within* the
argument of the primary functor. The secondary functor still contributes a
single slash.

For instance, combining $X/((Y/Z)\backslash V)$ with $Y/W$ gives
$X/((W/Z)\backslash V)$, with the
[interpretation](semantics.qvr.md#sharing-and-embedding)
$\lambda h.\ f\ (\lambda v\ z.\ g\ (h\ v\ z))$. The chart descends through
the argument of the primary, stacking its slashes, until it reaches the
result $Y$ of the secondary. It then replaces $Y$ with $W$ and restores the
stacked slashes. The outer slash of the result is held in `Emit` at the
bottom of the stack until the embedded argument has been reconstructed.
Requiring at least one entry above it rules out degree zero.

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

To generalize the single-argument schemata in (26)–(27) of the paper to
marked slashes, we stipulate that the secondary slash must license each
lift. We compare its direction first with that of the outer primary slash
and then with that of each embedded slash. A sequence containing both
harmonic and crossed steps thus requires a free secondary slash, as it does
in the [fixed-degree rule](modal.qvr.md#d-and-type-raising). We note that
this generalization is ours. The paper states the modal conditions for one
embedded slash only.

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

The [deeper examples](examples/deeper.qvr.md) exercise each signature at a
degree beyond the finite schemata. For the same operations on a single pair
of categories, with the degree as an argument, see
[`compose` and `lifted`](rules.qvr.md#composition).

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Hoyt, F., & Baldridge, J. (2008). A logical basis for the D combinator and normal form in CCG. *Proceedings of ACL-08: HLT*, 326–334. [aclanthology.org/P08-1038](https://aclanthology.org/P08-1038/)
- Kuhlmann, M., Koller, A., & Satta, G. (2010). The importance of rule restrictions in CCG. *Proceedings of the 48th Annual Meeting of the Association for Computational Linguistics*, 534–543. [aclanthology.org/P10-1055](https://aclanthology.org/P10-1055/)
