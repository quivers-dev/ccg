# Adding a lexicon and a local rule

Suppose we want bare nouns to have the distribution of noun phrases in a
particular grammar. We can add a rule taking `N` to `NP` to the rules we
inherit from the library and specify in the lexicon which entries can undergo
forward or backward raising. The resulting signature and lexicon are common
to both weighted grammars below.

```qvr
import ccg as C
import categorial as K
import ccg.normal_form as N
import std.semiring

object Token : FinSet 24
object Count : Real 1

# The local type change applies to nouns. The lexical entries for a and b
# specify the two directions of raising.
deduction signature Nominals
    extends C.TypeRaising, C.Coordination, C.Punctuation, K.HarmonicComposition[n <= 1]
    atoms NP, N
    rule bare_noun : span(I, J, N) |- span(I, J, NP)

lexicon Names for Nominals
    atoms a, b, c, d, f, g, h
    "a" : RaiseRight(NP, S) = a
    "b" : RaiseLeft(NP, S) = b
    "noun" : N = a
    "v" : Bwd(S, NP) = f
    "t" : Fwd(S, NP) = g
    "and" : Conj = c
    "start" : Initial = d
    "end" : Final = h
```

## Changing the semiring

What changes when we keep the lexicon fixed but change the semiring? With
unit weights, `Counting` gives the number of derivations, while `Viterbi`
gives the log weight of the best derivation. This weight is zero for every
sentence the grammar derives.

```qvr
deduction Sentences[W = std.semiring.Counting] : Token -> Token [start=S, depth=8]
    extends Nominals
    lexicon Names

deduction Best[W = std.semiring.Viterbi] : Token -> Token [start=S, depth=8]
    extends Nominals
    lexicon Names

program count : Token -> Count
    let chart = parse(Sentences, sentence)
    score total = chart.goal_weight()
    return total

program best : Token -> Count
    let chart = parse(Best, sentence)
    score maximum = chart.goal_weight()
    return maximum
```

The string *noun v* requires the local rule, while *a v* and *t b* require
raising in opposite directions. When the two conjuncts bear the same marker,
coordination can precede or follow raising, yielding two proofs of *a and a
v*.

The three proofs of *start a v* differ in what the initial punctuation mark
attaches to. It can attach to the expression bearing the raising marker, to
the result of raising, or to the entire sentence.

```qvr
test "a downstream grammar chooses its raising targets and semiring" [numbers=float64] =
    expect count(sentence=["noun", "v"]) == 1 within 1e-9
    expect count(sentence=["a", "v"]) == 1 within 1e-9
    expect count(sentence=["t", "b"]) == 1 within 1e-9
    expect count(sentence=["a", "and", "a", "v"]) == 2 within 1e-9
    expect count(sentence=["a", "and", "b", "v"]) == 0 within 1e-9
    expect count(sentence=["start", "a", "v"]) == 3 within 1e-9
    expect count(sentence=["a", "v", "end"]) == 2 within 1e-9
    expect best(sentence=["a", "v"]) == 0 within 1e-9
```

## Changing the normal form at a fixed degree bound

Consider the sequence `A/B`, `(B/H)/D`, `(D/E)/F`. Combining the first two
expressions gives `(A/H)/D`, which can combine with the third by another
forward composition of degree two. Combining the last two expressions first
would require the final composition to have degree three.

At bound two, excluding every forward composition whose primary premise is
itself the result of forward composition would thus eliminate the only
available analysis. The degree-sensitive restriction retains it.

To isolate the effect of this restriction in [Hockenmaier and Bisk (2010),
§4.1](https://aclanthology.org/C10-1053/), we give both charts the same
lexical entries, including a final word that takes the expected category as
its argument.

```qvr
deduction signature Inventory
    extends N.DegreeTwo
    atoms A, B, D, E, F, H

lexicon Chain for Inventory
    "a" : Fwd(A, B) = ot
    "b" : Fwd(Fwd(B, H), D) = ot
    "d" : Fwd(Fwd(D, E), F) = ot
    "s" : Bwd(S, Fwd(Fwd(Fwd(A, H), E), F)) = ot

deduction Strict[W = std.semiring.Counting] : Token -> Token [start=S, depth=10]
    extends Inventory, N.GeneralizedNormalForm[n <= 2]
    lexicon Chain

deduction Bounded[W = std.semiring.Counting] : Token -> Token [start=S, depth=10]
    extends Inventory, N.BoundedTwo
    lexicon Chain

program strict : Token -> Count
    let chart = parse(Strict, sentence)
    score total = chart.goal_weight()
    return total

program bounded : Token -> Count
    let chart = parse(Bounded, sentence)
    score total = chart.goal_weight()
    return total

test "at bound two the direction-only filter loses the sole B2 B2 proof" [numbers=float64] =
    expect strict(sentence=["a", "b", "d", "s"]) == 0 within 1e-9
    expect bounded(sentence=["a", "b", "d", "s"]) == 1 within 1e-9
```
