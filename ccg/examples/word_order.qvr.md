# A shared lexicon for two Multiset-CCG grammars

In [Multiset-CCG](../multiset.qvr.md), a predicate can combine with its
arguments in different orders because the application rules can discharge
different elements of the multiset first. For an argument to scramble across
a clause boundary, two predicates may also have to compose before either has
combined with all its arguments
([Hoffman, 1995, §§3 and 5.2](https://doi.org/10.3115/976973.977008)). To
see which word orders depend on composition, we give two grammars the same
lexicon and withhold composition from one of them.

## The inventory

The verbs `v` and `final` both take a nominative and an accusative argument,
$S \lbrace \mathit{Nom}, \mathit{Acc} \rbrace$, though `final` requires both
arguments to precede it, as a verb-final language would. In the other
entries, `matrix` takes a nominative and a clausal argument, and the
predicate of that clause, `embedded`, requires a genitive.

```qvr
import ccg.multiset as M
import std.semiring

object Token : FinSet 16
object Count : Real 1

deduction signature Cases
    extends M.Schema
    atoms Nom, Acc, Gen, Sub

lexicon Verbs for Cases
    atoms a, b, v, g, m
    "a" : Nom = a
    "b" : Acc = b
    "v" : Bag(Bag(S, EitherSide(Nom)), EitherSide(Acc)) = v
    "final" : Bag(Bag(S, OnLeft(Nom)), OnLeft(Acc)) = v
    "g" : Gen = g
    "embedded" : Bag(Sub, EitherSide(Gen)) = v
    "matrix" : Bag(Bag(S, EitherSide(Nom)), EitherSide(Sub)) = m
```

## Holding the lexicon fixed

Both grammars allow a functor to discharge an argument beneath one other
argument. Only `Free` also allows composition to transfer an unfilled
position from the secondary functor. For this lexicon it suffices to allow
the transfer of one such position.

```qvr
deduction Free[W = std.semiring.Counting] : Token -> Token [start=S, depth=9]
    extends Cases, M.Composition[n <= 1, m <= 1]
    lexicon Verbs

deduction Local[W = std.semiring.Counting] : Token -> Token [start=S, depth=9]
    extends Cases, M.Application[n <= 1]
    lexicon Verbs

program local : Token -> Count
    let chart = parse(Local, sentence)
    score total = chart.goal_weight()
    return total

program count : Token -> Count
    let chart = parse(Free, sentence)
    score total = chart.goal_weight()
    return total
```

## Counting the analyses

When the subject and object flank the verb, either can combine with it first,
giving two proofs. When both occur on the same side of the verb, only the
nearer one can combine with it first, giving one. Thus the number of proofs
depends on word order even when all the proofs yield the
[same interpretation](scrambling.qvr.md#the-six-transitive-orders). The
verb-final entry rejects an argument to its right, and neither verb accepts
two accusatives.

```qvr
test "an unrestricted two-slot verb and its verb-final counterpart" [numbers=float64] =
    expect count(sentence=["a", "b", "v"]) == 1 within 1e-9
    expect count(sentence=["b", "a", "v"]) == 1 within 1e-9
    expect count(sentence=["v", "a", "b"]) == 1 within 1e-9
    expect count(sentence=["v", "b", "a"]) == 1 within 1e-9
    expect count(sentence=["a", "v", "b"]) == 2 within 1e-9
    expect count(sentence=["b", "v", "a"]) == 2 within 1e-9
    expect count(sentence=["b", "a", "final"]) == 1 within 1e-9
    expect count(sentence=["b", "final", "a"]) == 0 within 1e-9
    expect count(sentence=["b", "v", "b"]) == 0 within 1e-9
```

In *a g embedded matrix*, the genitive and the embedded verb are adjacent, so
application can derive the embedded clause. In *g a embedded matrix*, the
matrix subject separates the genitive from the verb that requires it, forcing
the two verbs to compose, and only the grammar with composition derives the
string. The genitive cannot satisfy either of the matrix verb's original
requirements, so omitting the embedded verb leaves the string underivable in
both grammars.

```qvr
test "composition transfers the embedded argument into the matrix multiset" [numbers=float64] =
    expect local(sentence=["g", "a", "embedded", "matrix"]) == 0 within 1e-9
    expect local(sentence=["a", "g", "embedded", "matrix"]) == 1 within 1e-9
    expect count(sentence=["g", "a", "embedded", "matrix"]) == 1 within 1e-9
    expect count(sentence=["a", "embedded", "matrix", "g"]) == 2 within 1e-9
    expect count(sentence=["a", "g", "matrix"]) == 0 within 1e-9
```

## References

- Hoffman, B. (1995). Integrating "free" word order syntax and information structure. *Seventh Conference of the European Chapter of the Association for Computational Linguistics*, 245–252. [doi:10.3115/976973.977008](https://doi.org/10.3115/976973.977008)
