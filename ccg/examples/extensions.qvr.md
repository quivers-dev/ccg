# Adding a lexicon and a local rule

A grammar built on this package makes three choices that the
[rule signatures](../../ccg.qvr.md) leave open: which rules it admits, what
its lexicon assigns, and how it weights derivations. We illustrate each with
a small grammar for bare nouns. To let a bare noun occur where a noun phrase
is expected, as *dogs* does in *dogs bark*, we extend the signature with a
rule taking $N$ to $NP$. The lexicon specifies which entries can undergo
forward or backward [type raising](../../ccg.qvr.md#type-raising-binary-coordination-and-punctuation).
Two weighted grammars then inherit the same signature and use the same
lexicon.

In the lexicon, the entry for `a` bears the marker `RaiseRight(NP, S)`, which
licenses $S/(S\backslash NP)$, and the entry for `b` bears `RaiseLeft(NP, S)`,
which licenses $S\backslash(S/NP)$. The verbs `v` and `t` have the categories
$S\backslash NP$ and $S/NP$, so each combines with one of the raised
categories by application.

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

A deduction assigns each derivation the product of the weights of its
inferences and assigns the goal the sum over derivations, with the product
and the sum taken in a
[semiring](https://quivers.dev/reference/qvr/semirings/) that the grammar
selects ([Goodman, 1999](https://aclanthology.org/J99-4004/)). With unit
weights in the counting semiring $(\mathbb{N}, +, \times, 0, 1)$, the goal
weight is the number of derivations. In the Viterbi semiring over log
weights, $(\mathbb{R} \cup \lbrace -\infty \rbrace, \max, +, -\infty, 0)$,
it is the log weight of the best derivation, which is zero if the grammar
derives the sentence and every inference has unit weight.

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
v*. Conjuncts with different markers do not coordinate.

The three proofs of *start a v* differ in what the initial punctuation mark
attaches to. It can attach to the expression bearing the raising marker, to
the result of raising, or to the entire sentence. A final mark in *a v end*
can attach to the verb or to the sentence, giving two proofs.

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

Consider the sequence $A/B$, $(B/H)/D$, $(D/E)/F$. Combining the first two
expressions by $\mathbf{B}^2$ gives $(A/H)/D$, which combines with the third
by another forward composition of degree two to give $((A/H)/E)/F$.
Combining the last two expressions first gives $((B/H)/E)/F$, and the final
composition with $A/B$ would then have degree three.

When the degree is bounded at two, the only available analysis thus uses the
result of a forward composition as the primary premise of another forward
composition, which the directional restriction of
[Eisner (1996)](https://doi.org/10.3115/981863.981874) excludes. The
[degree-sensitive normal form](../normal_form.qvr.md#comparing-charts)
retains that derivation because both compositions have degree two.

To isolate the effect of this restriction in
[Hockenmaier and Bisk (2010, §4.1)](https://aclanthology.org/C10-1053/), we
give both charts the same lexical entries, including a final word that takes
the expected category as its argument. The chart `Strict` then finds no
derivation, and the chart `Bounded` finds one.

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

For restrictions stated on the modes of slashes instead of on rule
histories, see the [combinator tests](combinators.qvr.md). The
[derivation tests](derivations.qvr.md) apply the same normal-form policies
to explicit proofs.

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Goodman, J. (1999). Semiring parsing. *Computational Linguistics*, 25(4), 573–606. [aclanthology.org/J99-4004](https://aclanthology.org/J99-4004/)
- Hockenmaier, J., & Bisk, Y. (2010). Normal-form parsing for combinatory categorial grammars with generalized composition and type-raising. *Proceedings of the 23rd International Conference on Computational Linguistics (Coling 2010)*, 465–473. [aclanthology.org/C10-1053](https://aclanthology.org/C10-1053/)
