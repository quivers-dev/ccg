# Combinatory categorial grammar

The `ccg` package provides rules and proof operations for combinatory
categorial grammar (CCG). This module defines the chart signatures for
application, composition, substitution, type raising, and related rules.
To write a grammar with your own lexical entries, start with the
[worked extension](ccg/examples/extensions.qvr.md).

The [recursive rules](ccg/spines.qvr.md) extend composition to longer argument
spines. The [modal](ccg/modal.qvr.md) and [OpenCCG](ccg/openccg.qvr.md) modules
restrict which slashes can participate, while [Multiset-CCG](ccg/multiset.qvr.md)
changes how a functor selects its arguments. The
[normal-form](ccg/normal_form.qvr.md) and [proof](ccg/proof.qvr.md) modules let
us constrain or check particular derivations, and the
[semantics module](ccg/semantics.qvr.md) interprets a fragment with lambda terms.

## Writing a CCG

To compare the predictions of two CCGs for the same words, we can declare a signature for the categories they share
and write a `lexicon` for that signature. Each grammar extends the signature
with the rules it licenses for adjacent expressions. In the [worked grammars](ccg/examples/extensions.qvr.md),
we hold the lexical assignments fixed while varying the semiring or the
restrictions on composition.

## Composition

In `Fwd(X,Y)` and `Bwd(X,Y)`, `X` is the category that results when the
functor combines with a `Y` to its right and left, respectively. Crossed
composition transfers one to three arguments from the secondary functor, each
with a slash pointing in the direction opposite to that of the primary slash.

```qvr
# The crossed rules use the same slash categories as harmonic composition in
# categorial.

export import categorial as C

#! In forward crossed composition (B^n×>), X/Y combines with a functor taking
#! its arguments to the left. In backward crossed composition (B^n×<), X\Y
#! combines with one taking its arguments to the right. The default degrees
#! are one through three. Use `extends CrossedComposition[n <= k]` to lower
#! the bound.
export deduction signature CrossedComposition
    extends C.Application
    rule forward_crossed[n : Nat, e : C.Dir] : span(I, K, Fwd(X, Y)), span(K, J, Y |e Z ... n) |- span(I, J, X |e Z ... n)
    rule backward_crossed[n : Nat, e : C.Dir] : span(I, K, Y |e Z ... n), span(K, J, Bwd(X, Y)) |- span(I, J, X |e Z ... n)
    rules forward_crossed[n <= 3, e in {Bwd}] where n > 0, backward_crossed[n <= 3, e in {Fwd}] where n > 0

#! Allow harmonic and crossed composition in the same grammar.
export deduction signature Composition
    extends C.HarmonicComposition, CrossedComposition
```

## Substitution and coordination

In substitution (S), both functors take an argument of category `Z`, and a
single occurrence of `Z` satisfies both requirements. The [chart
tests](ccg/examples/combinators.qvr.md) vary the category sought by one of
the functors to distinguish this analysis from one in which only the
secondary functor takes the argument. In coordination, the identity
requirement holds of the categories on either side of `Conj`.

```qvr
export deduction signature Substitution
    extends C.Application
    rule forward_substitution : span(I, K, Fwd(Fwd(X, Y), Z)), span(K, J, Fwd(Y, Z)) |- span(I, J, Fwd(X, Z))
    rule backward_substitution : span(I, K, Bwd(Y, Z)), span(K, J, Bwd(Bwd(X, Y), Z)) |- span(I, J, Bwd(X, Z))

export deduction signature Coordination
    extends C.Categorial
    atoms Conj
    rule coordinate : span(I, K, X), span(K, L, Conj), span(L, J, X) |- span(I, J, X)
```

## Mixed directions

Each transferred slash in [Eisner (1996), §2,
(4)](https://aclanthology.org/P96-1011/) can point in either direction,
independently of the others. Thus `X/Y` can combine with `(Y/U)\V` to yield
`(X/U)\V`. Since `Composition` already licenses the cases in which all the
slashes point the same way, we require at least two of the directions to
differ in the rules added here. This ensures that the chart counts a homogeneous instance once. The
[recursive chart](ccg/spines.qvr.md) also admits compositions of higher
degree.

```qvr
#! Add the mixed cases at degrees two and three to the homogeneous instances
#! inherited from Composition.
export deduction signature GeneralizedComposition
    extends Composition
    rule forward_mixed2[n : Nat, e : C.Dir, f : C.Dir] : span(I, K, Fwd(X, Y)), span(K, J, f(e(Y, U), V)) |- span(I, J, f(e(X, U), V))
    rule backward_mixed2[n : Nat, e : C.Dir, f : C.Dir] : span(I, K, f(e(Y, U), V)), span(K, J, Bwd(X, Y)) |- span(I, J, f(e(X, U), V))
    rules forward_mixed2[n == 2] where e != f, backward_mixed2[n == 2] where e != f
    rule forward_mixed3[n : Nat, e : C.Dir, f : C.Dir, g : C.Dir] : span(I, K, Fwd(X, Y)), span(K, J, g(f(e(Y, U), V), W)) |- span(I, J, g(f(e(X, U), V), W))
    rule backward_mixed3[n : Nat, e : C.Dir, f : C.Dir, g : C.Dir] : span(I, K, g(f(e(Y, U), V), W)), span(K, J, Bwd(X, Y)) |- span(I, J, g(f(e(X, U), V), W))
    rules forward_mixed3[n == 3] where e != f || f != g, backward_mixed3[n == 3] where e != f || f != g
```

## Two ways of transmitting an argument

In crossed S, the slash taking the shared argument points in the direction
opposite to that of the inner slash ([Eisner 1996, §6,
(16)](https://aclanthology.org/P96-1011/)). D passes a function as an
argument to another function. For each direction of the primary functor,
independently choosing the direction of (i) its embedded slash and (ii) the
secondary slash yields four instances of D. [The modal
rules](ccg/modal.qvr.md) impose further conditions on which slashes license
each instance.

```qvr
#! In crossed substitution, the shared argument occurs on the side opposite
#! to the one specified by the inner slash.
export deduction signature CrossedSubstitution
    extends C.Application
    rule forward_crossed_substitution : span(I, K, Bwd(Fwd(X, Y), Z)), span(K, J, Bwd(Y, Z)) |- span(I, J, Bwd(X, Z))
    rule backward_crossed_substitution : span(I, K, Fwd(Y, Z)), span(K, J, Fwd(Bwd(X, Y), Z)) |- span(I, J, Fwd(X, Z))

#! In unmarked D, the direction of the secondary slash determines the outer
#! slash of the result, and the embedded slash of the primary determines its
#! inner slash.
export deduction signature DistributionSchema
    extends C.Application
    rule forward_distribution[n : Nat, i : C.Dir, e : C.Dir] : span(I, K, Fwd(X, Y |i Z ... n)), span(K, J, e(Y, W)) |- span(I, J, e(X, W |i Z ... n))
    rule backward_distribution[n : Nat, i : C.Dir, e : C.Dir] : span(I, K, e(Y, W)), span(K, J, Bwd(X, Y |i Z ... n)) |- span(I, J, e(X, W |i Z ... n))

export deduction signature Distribution
    extends DistributionSchema
    rules forward_distribution[n == 1], backward_distribution[n == 1]
```

## Predictive composition

Suppose `Y/W` and `W/Z` occur next to one another. A third expression might
require the category `Y/Z` that ordinary composition would derive from this
pair. [Wittenburg (1987), (9) and (11)](https://aclanthology.org/P87-1011/)
gives two ways for that expression to combine with just one member of the
pair.

With `X/(Y/Z)` on the left, the all-forward instance of D gives `X/(W/Z)`.
With `X\(Y/Z)` on the right, combining it with `W/Z` gives `X\(Y/W)`. Simply
reversing the slashes in the first rule would change the category sought by
the last word.

Rule (13) applies to a functor seeking a sentence that lacks an argument `Z`.
Combining the functor with a subject `NP` leaves it seeking a finite verb
phrase `S\NP` that lacks the same `Z`. The [chart
tests](ccg/examples/prediction.qvr.md) compare two grammars with a common
lexicon. Both inherit the category `NP` from `PredictiveInventory`, but only
the grammar extending `PredictiveSubject` allows this inference.

```qvr
export deduction signature PredictionSchema
    extends DistributionSchema
    rule predict_backward[n : Nat, i : C.Dir] : span(I, K, W |i Z ... n), span(K, J, Bwd(X, Y |i Z ... n)) |- span(I, J, Bwd(X, Fwd(Y, W)))
    rule predict_forward[n : Nat, i : C.Dir] : span(I, K, Fwd(X, Y |i Z ... n)), span(K, J, W |i Z ... n) |- span(I, J, Fwd(X, Bwd(Y, W)))

export deduction signature PredictiveComposition
    extends PredictionSchema
    rules forward_distribution[n == 1, i in {Fwd}, e in {Fwd}], predict_backward[n == 1, i in {Fwd}]

export deduction signature PredictiveInventory
    extends PredictiveComposition
    atoms NP

export deduction signature PredictiveSubject
    extends PredictiveInventory
    rule predict_subject : span(I, K, Fwd(X, Fwd(S, Z))), span(K, J, NP) |- span(I, J, Fwd(X, Fwd(Bwd(S, NP), Z)))
```

## Predicting generalized composition

Wittenburg (1987, p. 78) considers prediction for forward functional
composition. We generalize the analysis here to both directions of
composition, allowing the secondary functor to take a nonempty sequence Γ of
arguments whose slashes all point the same way.

Each row of the table specifies a pair that would compose to yield `YΓ`. The
two columns give the predictions made by a functor that seeks `YΓ` from the
left or from the right, respectively.

| Missing constituent | Prefix predicts | Suffix predicts |
| --- | --- | --- |
| `Y/W WΓ` | `X/(YΓ) Y/W ⇒ X/(WΓ)` | `WΓ X\(YΓ) ⇒ X\(Y/W)` |
| `WΓ Y\W` | `X/(YΓ) WΓ ⇒ X/(Y\W)` | `Y\W X\(YΓ) ⇒ X\(WΓ)` |

Each prediction rebrackets a particular instance of composition followed
by application. A grammar admitting both the prediction and ordinary B can
assign two analyses to the same sequence, as the [proof counts](ccg/examples/prediction.qvr.md#reintroducing-ordinary-composition)
show. Whether a grammar selects a single analysis depends on its
restrictions on other rules as well.

`GeneralizedPrediction` allows Γ to contain one to three arguments. To change
this bound or restrict the direction of the slashes, extend
`PredictionSchema` and instantiate the relevant rows directly.

```qvr
export deduction signature GeneralizedPrediction
    extends PredictionSchema
    rules forward_distribution[n <= 3, e in {Fwd}] where n > 0, predict_backward[n <= 3] where n > 0
    rules backward_distribution[n <= 3, e in {Bwd}] where n > 0, predict_forward[n <= 3] where n > 0
```

## Choosing the premises

In the binary analysis, the coordinator first combines with the right
conjunct to form a constituent, which `Pending` marks as still requiring a
left conjunct. The ternary rule combines all three expressions in a single
step. Choose one analysis when writing the grammar. [Hockenmaier and Bisk (2010), §2](https://aclanthology.org/C10-1053/)

To restrict the possible targets of type raising, a grammar can specify a
local rule that relates a source category to a target, taking into account
the features of the source or the categories available in the grammar. For
punctuation, the position of the mark determines which expression it attaches
to. An initial mark combines with the expression on its right and a final
mark with the one on its left.

```qvr
#! Give X conj X the binary analysis X (conj X). Use this signature in
#! grammars that omit the ternary Coordination rule.
export deduction signature BinaryCoordination
    extends C.Categorial
    atoms Conj, Pending
    rule mark_conjunct : span(I, K, Conj), span(K, J, X) |- span(I, J, Pending(X))
    rule finish_conjunction : span(I, K, X), span(K, J, Pending(X)) |- span(I, J, X)

#! A marker licenses raising from X to a particular target T. It can occur in
#! a lexical entry or be introduced by a local chart rule.
export deduction signature TypeRaising
    extends C.Categorial
    atoms RaiseRight, RaiseLeft
    rule raise_forward : span(I, J, RaiseRight(X, T)) |- span(I, J, Fwd(T, Bwd(T, X)))
    rule raise_backward : span(I, J, RaiseLeft(X, T)) |- span(I, J, Bwd(T, Fwd(T, X)))

#! Attaching a punctuation mark preserves the category of the adjacent
#! constituent.
export deduction signature Punctuation
    extends C.Categorial
    atoms Initial, Final
    rule initial : span(I, K, Initial), span(K, J, X) |- span(I, J, X)
    rule final : span(I, K, X), span(K, J, Final) |- span(I, J, X)
```
