# Which pair combines first?

In the sequence $X/(Y/Z)$, $Y/W$, $W/Z$, ordinary composition combines the
last two expressions, yielding the $Y/Z$ that the first one seeks. With
[predictive composition](../../ccg.qvr.md#predictive-composition), the first
two can combine first, deriving the category $X/(W/Z)$
([Wittenburg, 1987, (9)](https://doi.org/10.3115/981175.981186)). If we
place a functor of category $X\backslash(Y/Z)$ after the pair $Y/W$, $W/Z$,
the backward prediction in (11) lets it combine with $W/Z$ first. In either
case a single application completes the derivation.

A grammar that has the predictive rules and lacks ordinary composition
should thus assign each such sequence exactly one analysis. The first
grammar below tests this, and it also checks that prediction does not
license the pair in the wrong order.

```qvr
import ccg as C
import std.semiring

object Token : FinSet 12
object Count : Real 1

deduction signature Inventory
    extends C.PredictiveInventory
    atoms Y, Z, W, a, b, c

lexicon Entries for Inventory
    "prefix" : Fwd(S, Fwd(Y, Z)) = a
    "left" : Fwd(Y, W) = b
    "right" : Fwd(W, Z) = c
    "suffix" : Bwd(S, Fwd(Y, Z)) = a
    "topic" : Fwd(S, Fwd(S, NP)) = a
    "subject" : NP = b
    "verb" : Fwd(Bwd(S, NP), NP) = c

deduction Predict[W = std.semiring.Counting] : Token -> Token [start=S, depth=8]
    extends Inventory
    lexicon Entries

program count : Token -> Count
    let chart = parse(Predict, sentence)
    score total = chart.goal_weight()
    return total

test "each prediction provides exactly one analysis without ordinary B" [numbers=float64] =
    expect count(sentence=["prefix", "left", "right"]) == 1 within 1e-9
    expect count(sentence=["left", "right", "suffix"]) == 1 within 1e-9
    expect count(sentence=["prefix", "right", "left"]) == 0 within 1e-9
```

## Predicting a subject

In the subject example from (13), `topic` has the category $S/(S/NP)$ and
seeks a sentence missing a noun phrase. Once it combines with `subject`, the
expression it seeks is a transitive verb, $(S\backslash NP)/NP$. The second
grammar derives this category because it inherits `PredictiveSubject` in
addition to the two rules for predicting composition. The rule is specific
to subjects. Generating predictions for arbitrary sequences of combinators
would require a separate procedure.

```qvr
deduction Subject[W = std.semiring.Counting] : Token -> Token [start=S, depth=8]
    extends Inventory, C.PredictiveSubject
    lexicon Entries

program with_subject : Token -> Count
    let chart = parse(Subject, sentence)
    score total = chart.goal_weight()
    return total

test "an explicit subject prediction consumes the pending subject" [numbers=float64] =
    expect count(sentence=["topic", "subject", "verb"]) == 0 within 1e-9
    expect with_subject(sentence=["topic", "subject", "verb"]) == 1 within 1e-9
    expect with_subject(sentence=["topic", "subject", "right"]) == 0 within 1e-9
```

## Predicting more than one argument

For composition of degree two, we consider the predictions corresponding to
$Y/W\ \ (W/U)/V \Rightarrow (Y/U)/V$ and
$(W/U)/V\ \ Y\backslash W \Rightarrow (Y/U)/V$. A functor seeking the
resulting category may occur to the left or to the right of the pair, giving
the four cases of
[generalized prediction](../../ccg.qvr.md#predicting-generalized-composition).

When a rule eliminates both lists of arguments in a single step, their order
and the directions of their slashes must agree. The entries for `swap` and
`mix` break this agreement by interchanging the arguments and reversing one
slash, respectively.

```qvr
deduction signature Context
    extends C.GeneralizedPrediction[n <= 2]
    atoms Y, W, U, V, a, b, c

lexicon Pairs for Context
    "l" : Fwd(S, Fwd(Fwd(Y, U), V)) = a
    "r" : Bwd(S, Fwd(Fwd(Y, U), V)) = a
    "f" : Fwd(Y, W) = b
    "b" : Bwd(Y, W) = b
    "g" : Fwd(Fwd(W, U), V) = c
    "swap" : Fwd(Fwd(W, V), U) = c
    "mix" : Bwd(Fwd(W, U), V) = c

deduction Generalized[W = std.semiring.Counting] : Token -> Token [start=S, depth=10]
    extends Context
    lexicon Pairs

program generalized : Token -> Count
    let chart = parse(Generalized, sentence)
    score total = chart.goal_weight()
    return total

test "prediction preserves both argument positions and the missing functor's side" [numbers=float64, fuel=4000000] =
    expect generalized(sentence=["l", "f", "g"]) == 1 within 1e-9
    expect generalized(sentence=["f", "g", "r"]) == 1 within 1e-9
    expect generalized(sentence=["l", "g", "b"]) == 1 within 1e-9
    expect generalized(sentence=["g", "b", "r"]) == 1 within 1e-9
    expect generalized(sentence=["f", "swap", "r"]) == 0 within 1e-9
    expect generalized(sentence=["l", "f", "mix"]) == 0 within 1e-9
```

## Reintroducing ordinary composition

If the grammar admits ordinary composition alongside prediction, application
can take as its functor the result of prediction or as its argument the
result of composition. We should thus find two proofs for each of the strings
below. This is the spurious ambiguity that the predictive rules are meant to
replace, and it suggests that a grammar should adopt one of the two
inventories and not both, or else apply a
[normal form](../normal_form.qvr.md) to the union.

```qvr
deduction Both[W = std.semiring.Counting] : Token -> Token [start=S, depth=10]
    extends Context, C.Composition[n <= 2]
    lexicon Pairs

program both : Token -> Count
    let chart = parse(Both, sentence)
    score total = chart.goal_weight()
    return total

test "allowing ordinary composition restores the second analysis" [numbers=float64, fuel=4000000] =
    expect both(sentence=["l", "f", "g"]) == 2 within 1e-9
    expect both(sentence=["g", "b", "r"]) == 2 within 1e-9
```

## References

- Wittenburg, K. (1987). Predictive combinators: A method for efficient processing of combinatory categorial grammars. *25th Annual Meeting of the Association for Computational Linguistics*, 73–80. [doi:10.3115/981175.981186](https://doi.org/10.3115/981175.981186)
