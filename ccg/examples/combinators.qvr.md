# Which combinations reach the chart goal?

A chart reports a weight for its goal, not the categories it derives along
the way. To check the category that a combinator yields, we thus add a third
word that selects a functor of exactly that category. Changing the order of
the functor's arguments, or the direction or mode of one of its slashes,
then prevents the grammar from deriving $S$. Counting derivations also lets
us distinguish one use of a rule from two identical instances licensed by
different schemata.

The two grammars below inherit rules from the
[unmarked chart](../../ccg.qvr.md) and the
[four-mode chart](../modal.qvr.md), respectively. In `Mixed`, for instance,
the words `ab` and `buv` have the categories $A/B$ and
$(B/U)\backslash V$, and `auv` has the category
$S\backslash((A/U)\backslash V)$, so the three words derive $S$ just in
case composing the first two at degree two yields $(A/U)\backslash V$.

```qvr
# The last word selects the category that the first two words should derive.
import ccg as C
import ccg.modal as M
import std.semiring

object Word : FinSet 48
object Count : Real 1

deduction Mixed[W = std.semiring.Counting] : Word -> Word [start=S, depth=10]
    extends C.GeneralizedComposition, C.Substitution, C.CrossedSubstitution, C.Distribution
    atoms A, B, U, V, W, a, b, c, d
    lexicon
        "ab" : Fwd(A, B) = a
        "ba" : Bwd(A, B) = a
        "buv" : Bwd(Fwd(B, U), V) = b
        "buvw" : Fwd(Bwd(Fwd(B, U), V), W) = b
        "buu" : Fwd(Fwd(B, U), U) = b
        "auv" : Bwd(S, Bwd(Fwd(A, U), V)) = c
        "auvw" : Fwd(S, Fwd(Bwd(Fwd(A, U), V), W)) = c
        "auu" : Bwd(S, Fwd(Fwd(A, U), U)) = c
        "z" : Bwd(Fwd(A, B), U) = d
        "bu" : Bwd(B, U) = b
        "bv" : Bwd(B, V) = b
        "au" : Bwd(S, Bwd(A, U)) = c
        "dy" : Fwd(A, Bwd(B, U)) = a
        "dv" : Fwd(B, V) = b
        "duv" : Bwd(S, Fwd(A, Bwd(V, U))) = c
```

## Testing permissions on the two premises

The categories in `Mixed` have unmarked slashes. In `Modes`, we can hold the
arguments fixed and vary the permission on one slash at a time. The final
words `au-h` and `au-x` differ in the mode they require on the result,
$A/_{\diamond} U$ and $A/_{\times} U$, respectively, which allows us to ask
both whether the premises combine and which mode the combination yields.

```qvr
deduction Modes[W = std.semiring.Counting] : Word -> Word [start=S, depth=10]
    extends M.ModalGeneralized, M.ModalDistribution, M.ModalRaising, M.ModalSubstitution
    atoms A, B, U, V, a, b, c
    lexicon
        "ab" : ModeFwd(Free, A, B) = a
        "ba" : ModeBwd(Free, A, B) = a
        "ab-star" : ModeFwd(Star, A, B) = a
        "bu" : ModeFwd(Free, B, U) = b
        "bu-star" : ModeFwd(Star, B, U) = b
        "bu-h" : ModeFwd(Harmonic, B, U) = b
        "bu-x" : ModeFwd(Crossed, B, U) = b
        "au-h" : ModeBwd(Star, S, ModeFwd(Harmonic, A, U)) = c
        "au-x" : ModeBwd(Star, S, ModeFwd(Crossed, A, U)) = c
        "share" : ModeFwd(Free, ModeFwd(Harmonic, A, B), U) = a
        "share-outer" : ModeFwd(Star, ModeFwd(Harmonic, A, B), U) = a
        "share-inner" : ModeFwd(Free, ModeFwd(Star, A, B), U) = a
        "share-x" : ModeFwd(Free, ModeBwd(Crossed, A, B), U) = a
        "au-free" : ModeBwd(Star, S, ModeFwd(Free, A, U)) = c
        "unknown" : ModeFwd(A, S, U) = a
        "star" : ModeFwd(Star, S, U) = a
        "u" : U = b
        "lift" : LiftRight(Star, U, S) = a
        "predicate" : ModeBwd(Star, S, U) = b
        "dy" : ModeFwd(Harmonic, A, ModeBwd(Crossed, B, V)) = a
        "d-check" : ModeBwd(Star, S, ModeFwd(Harmonic, A, ModeBwd(Crossed, U, V))) = c
        "buv" : ModeBwd(Star, ModeFwd(Free, B, U), V) = b
        "auv" : ModeBwd(Star, S, ModeBwd(Star, ModeFwd(Harmonic, A, U), V)) = c

program count_mixed : Word -> Count
    let chart = parse(Mixed, sentence)
    score count = chart.goal_weight()
    return count

program count_modal : Word -> Count
    let chart = parse(Modes, sentence)
    score count = chart.goal_weight()
    return count
```

## Independent slash directions

The mixed instances of [Eisner (1996, §2, (4))](https://doi.org/10.3115/981863.981874)
transfer two arguments in forward composition and three in backward
composition. Adding these instances to the grammar should leave the number
of proofs for the wholly forward case at one, since the
[mixed rules](../../ccg.qvr.md#mixed-directions) exclude the homogeneous
assignments of directions.

In substitution, both premises require the same argument. In D, combining
with the secondary functor changes the result of the argument sought by the
primary, while leaving that argument's own requirements in place. The tests
vary the categories to check both inferences: replacing the secondary
$B\backslash U$ with $B\backslash V$ leaves substitution without a shared
argument, and replacing $B/V$ with $B\backslash V$ reverses the outer slash
of the result of D, which the final word does not select.

```qvr
test "mixed slashes preserve direction, and homogeneous spines occur once" [numbers=float64] =
    expect count_mixed(sentence=["ab", "buv", "auv"]) == 1 within 1e-9
    expect count_mixed(sentence=["auvw", "buvw", "ba"]) == 1 within 1e-9
    expect count_mixed(sentence=["ab", "buu", "auu"]) == 1 within 1e-9
    expect count_mixed(sentence=["ab", "buv", "auu"]) == 0 within 1e-9

test "S shares an argument while D embeds one" [numbers=float64] =
    expect count_mixed(sentence=["z", "bu", "au"]) == 1 within 1e-9
    expect count_mixed(sentence=["z", "bv", "au"]) == 0 within 1e-9
    expect count_mixed(sentence=["dy", "dv", "duv"]) == 1 within 1e-9
    expect count_mixed(sentence=["dy", "bv", "duv"]) == 0 within 1e-9
```

## Application, composition, raising and D

If one of the participating slashes bears a star, the functors cannot
compose, even if the other slash is free. In the D example, the secondary
slash has to be free, since the step requires both harmonic and crossed
combination ([Hoyt & Baldridge, 2008, (26)](https://aclanthology.org/P08-1038/)).
For raising, we check that the two new slashes bear the same mode. A slash
whose mode is not one of the [four](../modal.qvr.md#the-four-modes), as in
the entry `unknown`, does not license even application.

```qvr
test "both slashes must admit composition" [numbers=float64] =
    expect count_modal(sentence=["star", "u"]) == 1 within 1e-9
    expect count_modal(sentence=["lift", "predicate"]) == 1 within 1e-9
    expect count_modal(sentence=["ab", "buv", "auv"]) == 1 within 1e-9
    expect count_modal(sentence=["dy", "bu", "d-check"]) == 1 within 1e-9
    expect count_modal(sentence=["dy", "bu-h", "d-check"]) == 0 within 1e-9
    expect count_modal(sentence=["dy", "bu-x", "d-check"]) == 0 within 1e-9
    expect count_modal(sentence=["unknown", "u"]) == 0 within 1e-9
    expect count_modal(sentence=["ab", "bu", "au-h"]) == 1 within 1e-9
    expect count_modal(sentence=["ab", "bu-h", "au-h"]) == 1 within 1e-9
    expect count_modal(sentence=["ab-star", "bu", "au-h"]) == 0 within 1e-9
    expect count_modal(sentence=["ab", "bu-star", "au-h"]) == 0 within 1e-9
    expect count_modal(sentence=["ab", "bu-x", "au-h"]) == 0 within 1e-9
    expect count_modal(sentence=["bu-x", "ba", "au-x"]) == 1 within 1e-9
    expect count_modal(sentence=["bu-h", "ba", "au-x"]) == 0 within 1e-9
```

## Checking the three slashes in S

Changing the mode on any one of three slashes can rule out
[substitution](../modal.qvr.md#modal-substitution). When substitution
succeeds, both the forward harmonic instance and the backward crossed
instance retain the primary's free outer slash. Thus even the harmonic
instance fails to combine with `au-h`, which requires the result to bear a
harmonic slash.

```qvr
test "modal S checks both copies and retains the primary's outer mode" [numbers=float64] =
    expect count_modal(sentence=["share", "bu-h", "au-free"]) == 1 within 1e-9
    expect count_modal(sentence=["share", "bu-h", "au-h"]) == 0 within 1e-9
    expect count_modal(sentence=["share", "bu-star", "au-free"]) == 0 within 1e-9
    expect count_modal(sentence=["share-outer", "bu", "au-free"]) == 0 within 1e-9
    expect count_modal(sentence=["share-inner", "bu", "au-free"]) == 0 within 1e-9
    expect count_modal(sentence=["bu-x", "share-x", "au-free"]) == 1 within 1e-9
    expect count_modal(sentence=["bu-h", "share-x", "au-free"]) == 0 within 1e-9
```

## Binary coordination

In the binary analysis of [Hockenmaier and Bisk (2010, §2)](https://aclanthology.org/C10-1053/),
the coordinator combines with the right conjunct before the resulting
constituent combines with the left conjunct. Removing the coordinator
prevents the first combination, while changing the category of one conjunct
leaves the second without a match.

```qvr
deduction Two[W = std.semiring.Counting] : Word -> Word [start=S, depth=6]
    extends C.BinaryCoordination
    atoms X, a, b, c
    lexicon
        "s" : S = a
        "x" : X = b
        "and" : Conj = c

program count_two : Word -> Count
    let chart = parse(Two, sentence)
    score count = chart.goal_weight()
    return count

test "binary coordination requires matching conjuncts and a coordinator" [numbers=float64] =
    expect count_two(sentence=["s", "and", "s"]) == 1 within 1e-9
    expect count_two(sentence=["s", "and", "x"]) == 0 within 1e-9
    expect count_two(sentence=["s", "s"]) == 0 within 1e-9
```

The [conformance tests](conformance.qvr.md) compare the categories these
rules derive directly, without a selecting word, and the
[deeper examples](deeper.qvr.md) repeat the comparison at degrees beyond
the finite schemata.

## References

- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Hockenmaier, J., & Bisk, Y. (2010). Normal-form parsing for combinatory categorial grammars with generalized composition and type-raising. *Proceedings of the 23rd International Conference on Computational Linguistics (Coling 2010)*, 465–473. [aclanthology.org/C10-1053](https://aclanthology.org/C10-1053/)
- Hoyt, F., & Baldridge, J. (2008). A logical basis for the D combinator and normal form in CCG. *Proceedings of ACL-08: HLT*, 326–334. [aclanthology.org/P08-1038](https://aclanthology.org/P08-1038/)
