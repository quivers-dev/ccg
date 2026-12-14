# Which word fills which argument?

The [dependency analysis](../dependencies.qvr.md) relates the words of a
derivation by the argument positions they fill. To check it, we give each
proof below the dependencies we expect on linguistic grounds and compare
them with the ones the analysis returns. We also vary the proof while
holding the words fixed, since two proofs of the same string should agree in
their dependencies exactly when they differ only in the order in which the
same functors receive the same arguments.

In each test, the positions of the words follow their order in the string,
beginning at zero. The grammar places no restriction on which categories a
rule can combine, so every rejection below is due either to the categories
themselves or to the [normal-form policy](../normal_form.qvr.md#local-restrictions).

```qvr
import grammar.sign as G
import categorial as C
import ccg.dependencies as A
import ccg.normal_form as N
import ccg.proof as P
import ccg.rules as R
import std.data as D
import std.syntax.lambda as L

define permit(step : N.History, primary : C.Category, secondary : C.Category) : D.Option[R.Crossing] !{} =
    return D.Some(R.Both)

# The analysis ignores the meanings in the assignment, so every word can
# bear the same placeholder.
define word(c : C.Category) : G.Sign[C.Category] !{} =
    return G.Paired(c, L.Const("m", L.Unknown("m")))

define signs(words : D.List[G.Sign[C.Category]]) : D.List[G.Sign[C.Category]] !{} =
    return words

define listed(found : D.List[A.Dependency]) : D.List[A.Dependency] !{} =
    return found

define found(analysis : A.Analysis) : D.Option[D.List[A.Dependency]] !{} =
    case analysis
        A.Resolved(_, dependencies) =>
            return D.Some(dependencies)
        A.Unresolved(_) =>
            return D.None

define x(position : Int) : L.Lambda.Term !{} =
    return L.Lambda.Term.var(position)
```

## One reading, two derivations

*Jo likes Mo* has a derivation by two applications and a derivation in which
the subject is raised and composed with the verb before the object arrives.
In both, *Mo* fills the first argument position of *likes*, which
corresponds to the outer slash of $(S\backslash NP)/NP$, and *Jo* fills the
second. The two analyses are thus equivalent, and their common skeleton is
$x_1\ x_2\ x_0$.

Under the `Eisner` policy, the second derivation is rejected at its final
step, whose primary premise is the result of a forward composition. The
analysis reports that step and its span. Stopping the second derivation
before the object arrives yields a constituent of category $S/NP$ in which
only the subject position is filled.

```qvr
test "application and raising with composition yield one skeleton" =
    let np = C.Atom("NP")
    let s = C.Atom("S")
    let words = signs(D.Cons(word(np), D.Cons(word(C.Over(C.Under(s, np), np)), D.Cons(word(np), D.Nil))))
    let plain = P.Join(N.B(C.Left, 0), P.Word, P.Join(N.B(C.Right, 0), P.Word, P.Word))
    let prefix = P.Join(N.B(C.Right, 1), P.Raise(C.Right, C.Plain, s, P.Word), P.Word)
    let last = N.B(C.Right, 0)
    let raised = P.Join(last, prefix, P.Word)
    let expected = listed(D.Cons(A.Depends(1, 0, 2), D.Cons(A.Depends(1, 1, 0), D.Nil)))
    let first = A.analyze(R.Innermost, N.All, permit, plain, words)
    let second = A.analyze(R.Innermost, N.All, permit, raised, words)
    expect first == A.Resolved(G.Paired(s, L.App(L.App(x(1), x(2)), x(0))), expected)
    expect found(second) == D.Some(expected)
    expect A.equivalent(first, second)
    expect A.analyze(R.Innermost, N.Eisner, permit, plain, words) == first
    expect A.analyze(R.Innermost, N.Eisner, permit, raised, words) == A.Unresolved(P.RuleFailed(last, 0, 3))

test "an incomplete constituent leaves the open position without a dependency" =
    let np = C.Atom("NP")
    let s = C.Atom("S")
    let words = signs(D.Cons(word(np), D.Cons(word(C.Over(C.Under(s, np), np)), D.Nil)))
    let prefix = P.Join(N.B(C.Right, 1), P.Raise(C.Right, C.Plain, s, P.Word), P.Word)
    let skeleton = L.Lam(L.App(L.App(x(2), x(0)), x(1)))
    let expected = listed(D.Cons(A.Depends(1, 1, 0), D.Nil))
    expect A.analyze(R.Innermost, N.All, permit, prefix, words) == A.Resolved(G.Paired(C.Over(s, np), skeleton), expected)
```

## Arguments shared under coordination

In *Jo likes and Mo hates beans*, each conjunct has the category $S/NP$, and
the object combines with the coordinate structure as a whole. Since the
coordinator is interpreted [pointwise](../dependencies.qvr.md#coordination),
*beans* fills the object position of both verbs. The coordinator itself
takes the two conjuncts as its arguments, each headed by its verb.

In *Jo cooked and ate beans*, the conjuncts are transitive verbs, so the
coordinate structure passes on two arguments. Both the object and the
subject are shared.

```qvr
test "right-node raising relates the object to both verbs" =
    let np = C.Atom("NP")
    let s = C.Atom("S")
    let verb = C.Over(C.Under(s, np), np)
    let rest = signs(D.Cons(word(np), D.Cons(word(verb), D.Cons(word(np), D.Nil))))
    let words = signs(D.Cons(word(np), D.Cons(word(verb), D.Cons(word(C.Atom("conj")), rest))))
    let clause = P.Join(N.B(C.Right, 1), P.Raise(C.Right, C.Plain, s, P.Word), P.Word)
    let proof = P.Join(N.B(C.Right, 0), P.Conjoin(clause, clause), P.Word)
    let verbs = listed(D.Cons(A.Depends(4, 0, 5), D.Cons(A.Depends(4, 1, 3), D.Nil)))
    let coordinator = listed(D.Cons(A.Depends(2, 0, 1), D.Cons(A.Depends(2, 1, 4), verbs)))
    let expected = listed(D.Cons(A.Depends(1, 0, 5), D.Cons(A.Depends(1, 1, 0), coordinator)))
    expect found(A.analyze(R.Innermost, N.All, permit, proof, words)) == D.Some(expected)

test "coordinated transitive verbs share both of their arguments" =
    let np = C.Atom("NP")
    let s = C.Atom("S")
    let verb = C.Over(C.Under(s, np), np)
    let rest = signs(D.Cons(word(C.Atom("conj")), D.Cons(word(verb), D.Cons(word(np), D.Nil))))
    let words = signs(D.Cons(word(np), D.Cons(word(verb), rest)))
    let predicate = P.Join(N.B(C.Right, 0), P.Conjoin(P.Word, P.Word), P.Word)
    let proof = P.Join(N.B(C.Left, 0), P.Word, predicate)
    let second = listed(D.Cons(A.Depends(3, 0, 4), D.Cons(A.Depends(3, 1, 0), D.Nil)))
    let coordinator = listed(D.Cons(A.Depends(2, 0, 1), D.Cons(A.Depends(2, 1, 3), second)))
    let expected = listed(D.Cons(A.Depends(1, 0, 4), D.Cons(A.Depends(1, 1, 0), coordinator)))
    let both = L.App(L.App(x(2), L.App(L.App(x(1), x(4)), x(0))), L.App(L.App(x(3), x(4)), x(0)))
    expect A.analyze(R.Innermost, N.All, permit, proof, words) == A.Resolved(G.Paired(s, both), expected)
```

## One word in two positions

Backward crossed substitution combines *filed*, of category $VP/NP$, with
*without reading*, of category $(VP\backslash VP)/NP$, into a constituent
that seeks a single object ([Steedman, 1987](https://doi.org/10.1007/BF00134555)).
We treat *without reading* as one word. Its meaning receives the object and
then the verb phrase it modifies, and the verb receives the same object.
*Articles* at position two thus fills an argument position of both of the
other words.

```qvr
test "substitution gives the shared object two dependencies" =
    let np = C.Atom("NP")
    let vp = C.Atom("VP")
    let filed = word(C.Over(vp, np))
    let without = word(C.Over(C.Under(vp, vp), np))
    let words = signs(D.Cons(filed, D.Cons(without, D.Cons(word(np), D.Nil))))
    let shared = P.Join(N.Substituted(C.Left), P.Word, P.Word)
    let proof = P.Join(N.B(C.Right, 0), shared, P.Word)
    let modifier = listed(D.Cons(A.Depends(1, 0, 2), D.Cons(A.Depends(1, 1, 0), D.Nil)))
    let expected = listed(D.Cons(A.Depends(0, 0, 2), modifier))
    let skeleton = L.App(L.App(x(1), x(2)), L.App(x(0), x(2)))
    expect A.analyze(R.Innermost, N.All, permit, proof, words) == A.Resolved(G.Paired(vp, skeleton), expected)
```

## Two readings

The two derivations of *old men and women* differ in what the adjective
modifies. When *old* applies to *men* alone, its argument is headed by
*men*, and the first conjunct is headed by *old*, the functor of *old men*.
When *old* applies to the coordinate structure, its argument is headed by
the coordinator. The two analyses share the dependencies of the coordinator
on the second conjunct and are not equivalent.

```qvr
test "an attachment ambiguity yields distinct dependencies" =
    let n = C.Atom("N")
    let rest = signs(D.Cons(word(C.Atom("conj")), D.Cons(word(n), D.Nil)))
    let words = signs(D.Cons(word(C.Over(n, n)), D.Cons(word(n), rest)))
    let narrow = P.Conjoin(P.Join(N.B(C.Right, 0), P.Word, P.Word), P.Word)
    let wide = P.Join(N.B(C.Right, 0), P.Word, P.Conjoin(P.Word, P.Word))
    let first = A.analyze(R.Innermost, N.All, permit, narrow, words)
    let second = A.analyze(R.Innermost, N.All, permit, wide, words)
    let right = listed(D.Cons(A.Depends(2, 1, 3), D.Nil))
    expect found(first) == D.Some(listed(D.Cons(A.Depends(0, 0, 1), D.Cons(A.Depends(2, 0, 0), right))))
    expect found(second) == D.Some(listed(D.Cons(A.Depends(0, 0, 2), D.Cons(A.Depends(2, 0, 1), right))))
    expect not A.equivalent(first, second)
    expect A.equivalent(first, first)
```

## Raising in the lexicon and in the grammar

A noun phrase that the grammar raises is recorded as an argument of the verb
it combines with. A quantifier whose lexical category is already
$S/(S\backslash NP)$ instead takes the verb as its argument, as its category
states. The analysis reflects the lexical assignment in both cases, and so
the direction of the dependency distinguishes them.

A type change contributes a constant that is not a word. The bare noun in
*dogs bark* thus fills the subject position even though the verb's argument
is the result of applying the conversion's operator to the noun.

```qvr
test "the direction of a dependency follows the lexical category" =
    let np = C.Atom("NP")
    let s = C.Atom("S")
    let verb = word(C.Under(s, np))
    let apply = N.B(C.Right, 0)
    let derived = P.Join(apply, P.Raise(C.Right, C.Plain, s, P.Word), P.Word)
    let lexical = P.Join(apply, P.Word, P.Word)
    let quantifier = word(C.Over(s, C.Under(s, np)))
    let plain = signs(D.Cons(word(np), D.Cons(verb, D.Nil)))
    let raised = signs(D.Cons(quantifier, D.Cons(verb, D.Nil)))
    expect found(A.analyze(R.Innermost, N.All, permit, derived, plain)) == D.Some(listed(D.Cons(A.Depends(1, 0, 0), D.Nil)))
    expect found(A.analyze(R.Innermost, N.All, permit, lexical, raised)) == D.Some(listed(D.Cons(A.Depends(0, 0, 1), D.Nil)))
    expect A.analyze(R.Innermost, N.All, permit, lexical, plain) == A.Unresolved(P.RuleFailed(apply, 0, 2))

test "a type change is transparent to the dependency it mediates" =
    let n = C.Atom("N")
    let np = C.Atom("NP")
    let s = C.Atom("S")
    let op = L.Const("kind", L.Unknown("kind"))
    let change = P.Convert(n, np, op)
    let words = signs(D.Cons(word(n), D.Cons(word(C.Under(s, np)), D.Nil)))
    let proof = P.Join(N.B(C.Left, 0), P.Change(0, P.Word), P.Word)
    let expected = listed(D.Cons(A.Depends(1, 0, 0), D.Nil))
    expect A.analyze_with_changes(D.Cons(change, D.Nil), R.Innermost, N.All, permit, proof, words) == A.Resolved(G.Paired(s, L.App(x(1), L.App(op, x(0)))), expected)
    expect A.analyze(R.Innermost, N.All, permit, proof, words) == A.Unresolved(P.MissingConversion(0, 0))
```

## Rejected proofs

An analysis is defined only for a proof that the checker accepts. When a
step fails, a word is missing, or part of the assignment is left unread, the
analysis carries the inspector's report, and it is equivalent to no other
analysis, including itself.

```qvr
test "an unresolved analysis reports the first problem and is equivalent to nothing" =
    let np = C.Atom("NP")
    let s = C.Atom("S")
    let words = signs(D.Cons(word(np), D.Cons(word(C.Under(s, np)), D.Nil)))
    let proof = P.Join(N.B(C.Left, 0), P.Word, P.Word)
    let good = A.analyze(R.Innermost, N.All, permit, proof, words)
    let short = A.analyze(R.Innermost, N.All, permit, proof, signs(D.Cons(word(np), D.Nil)))
    let unread = A.analyze(R.Innermost, N.All, permit, P.Word, words)
    expect found(good) == D.Some(listed(D.Cons(A.Depends(1, 0, 0), D.Nil)))
    expect short == A.Unresolved(P.MissingWord(1))
    expect unread == A.Unresolved(P.UnusedWord(1))
    expect not A.equivalent(short, short)
    expect not A.equivalent(good, unread)
```

The [inspection examples](inspection.qvr.md) give the intermediate signs of
proofs like these, and the [derivation tests](derivations.qvr.md) vary the
grammar's restrictions on them.

## References

- Steedman, M. (1987). Combinatory grammars and parasitic gaps. *Natural Language and Linguistic Theory*, 5(3), 403–439. [doi:10.1007/BF00134555](https://doi.org/10.1007/BF00134555)
