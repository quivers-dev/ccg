# When does a slash become inert?

Can the status of an inner slash depend on the presence of an outer one? In
[Kuhlmann, Koller and Satta (2015), Example 11,
(12)–(13)](https://aclanthology.org/J15-2002/), the secondary functor takes
both arguments to its left, though only the inner slash bears a leftward
type. The outer slash bears a rightward type, giving rise to the only
mismatch. Removing that slash should thus change the status of the *inner*
slash in the result.

```qvr
import ccg.openccg as O
import std.semiring

object Word : FinSet 24
object Count : Real 1

deduction Two[W = std.semiring.Counting] : Word -> Word [start=S, depth=16, tolerance=0.0]
    extends O.Composition[n <= 2]
    atoms A, B, U, V, a, b, c
    lexicon
        "p" : ModeFwd(Mark(Active, CrossRight), A, B) = a
        "wrong" : ModeFwd(Mark(Active, FreeLeft), A, B) = a
        "short" : ModeBwd(Mark(Active, CrossLeft), B, V) = b
        "long" : ModeBwd(Mark(Active, CrossRight), ModeBwd(Mark(Active, CrossLeft), B, V), U) = b
        "plus" : ModeBwd(Mark(Active, Star), S, ModeBwd(Mark(Active, CrossLeft), A, V)) = c
        "minus" : ModeBwd(Mark(Active, Star), S, ModeBwd(Mark(Inert, CrossLeft), A, V)) = c
        "both" : ModeBwd(Mark(Active, Star), S, ModeBwd(Mark(Inert, CrossRight), ModeBwd(Mark(Inert, CrossLeft), A, V), U)) = c
        "partial" : ModeBwd(Mark(Active, Star), S, ModeBwd(Mark(Inert, CrossRight), ModeBwd(Mark(Active, CrossLeft), A, V), U)) = c
        "app" : ModeFwd(Mark(Active, FreeLeft), S, U) = a
        "blocked" : ModeFwd(Mark(Inert, FreeLeft), S, U) = a
        "u" : U = b

program count : Word -> Count
    let chart = parse(Two, sentence)
    score total = chart.goal_weight()
    return total

test "a contrary outer slash changes the status of both transferred slashes" [numbers=float64, fuel=4000000] =
    expect count(sentence=["p", "long", "both"]) == 1 within 1e-9
    expect count(sentence=["p", "long", "partial"]) == 0 within 1e-9
    expect count(sentence=["p", "short", "plus"]) == 1 within 1e-9
    expect count(sentence=["p", "short", "minus"]) == 0 within 1e-9
```

## Activity on the primary

With `wrong` as the primary, the mismatch comes from the primary slash
itself. Even the shorter secondary premise now yields an inert slash in the
result. The constituent bearing that slash can serve as the argument of
`minus`, though it cannot itself apply. Compare `app` and `blocked`, which
differ only in the activity of the slash.

```qvr
test "preference affects crossed B and activity affects application" [numbers=float64, fuel=4000000] =
    expect count(sentence=["wrong", "short", "minus"]) == 1 within 1e-9
    expect count(sentence=["wrong", "short", "plus"]) == 0 within 1e-9
    expect count(sentence=["app", "u"]) == 1 within 1e-9
    expect count(sentence=["blocked", "u"]) == 0 within 1e-9
```

## Changing the degree bound

The [independent tests](../../checks/test_ccg_formalisms.py)
compare grammars allowing composition up to degree one, up to degree two, and
at any degree. For each sequence of one to four slash directions, we give all
three grammars the same pair of lexical items. Even the grammar allowing
arbitrary degree excludes mixed directions. With just two items, we can
inspect every resulting category before a third expression has a chance to
combine with it.
