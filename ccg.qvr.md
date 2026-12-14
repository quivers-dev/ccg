# Combinatory categorial grammar

A [combinatory categorial grammar](https://ncatlab.org/nlab/show/combinatory+categorial+grammar)
(CCG) locates nearly all of what distinguishes one language from another in
its lexicon. Each word is assigned one or more *categories*, which state
what the word combines with and on which side, and a small inventory of
*combinatory rules* determines how adjacent categories combine
([Steedman, 2000](https://doi.org/10.7551/mitpress/6591.001.0001);
[Steedman & Baldridge, 2011](https://doi.org/10.1002/9781444395037.ch5)).
Two analyses of the same construction may thus share a lexicon and differ
only in which rules they admit, to what degree, and under what restrictions.

This module provides the rules as chart signatures that a grammar selects
and bounds independently of its lexicon. It defines application, harmonic
and crossed composition, substitution, the D combinator, predictive
composition, type raising, coordination, and punctuation over the plain
slashes of [`categorial`](https://github.com/quivers-dev/categorial/blob/main/categorial.qvr.md).
We first fix the notation for categories and state the rules, and we then
give each family of signatures in turn. The final section relates the
choices a grammar makes among them to what is known about the generative
capacity and parsing complexity of CCG. To write a grammar with a lexicon of
its own, begin with the [worked extension](ccg/examples/extensions.qvr.md).

## Categories and rules

The categories over a set of atoms $A$ are given by

$$X ::= A \mid X/Y \mid X\backslash Y,$$

where $X/Y$ is a functor that yields an $X$ when it finds a $Y$ to its
right, and $X\backslash Y$ is one that yields an $X$ when it finds a $Y$ to
its left. In both cases the result precedes the argument, so the transitive
verb *likes* has the category $(S\backslash NP)/NP$. A signature writes
these as `Fwd(X, Y)` and `Bwd(X, Y)`, and we write $X|Y$ when the direction
of a slash is immaterial.

A combinatory rule relates the categories of two adjacent constituents to
the category of their concatenation. As a rule of a
[deductive parser](https://doi.org/10.1016/0743-1066(95)00035-I), it derives
an item $[i, j, X]$, which states that the words from position $i$ up to
position $j$ form a constituent of category $X$, from items over $[i, k]$
and $[k, j]$. The two rules of application, which this module inherits from
`categorial`, are the base case:

$$\frac{X/Y \qquad Y}{X}\ {>} \qquad\qquad \frac{Y \qquad X\backslash Y}{X}\ {<}$$

In each binary rule we refer to the functor whose outermost argument is
consumed as the *primary* premise and to the other as the *secondary*
premise. A grammar restricted to application is an
[AB grammar](https://doi.org/10.2307/410452) and generates a context-free
language. The remaining rules extend this base with the combinators
$\mathbf{B}$, $\mathbf{T}$, and $\mathbf{S}$ of
[combinatory logic](https://en.wikipedia.org/wiki/Combinatory_logic), whose
interpretations as lambda terms we give in the
[semantics module](ccg/semantics.qvr.md#the-combinators-as-lambda-terms).

To compare the predictions of two grammars for the same words, we declare a
signature for the categories they share and write a `lexicon` for that
signature. Each grammar then extends the signature with the rules it
licenses and selects a [semiring](https://quivers.dev/reference/qvr/semirings/)
in which to weight derivations.

## Composition

Composition ($\mathbf{B}$) combines a functor with another functor whose
result it seeks, passing the arguments of the latter on to the result. In
the composition of *degree* $n$, the secondary premise still lacks $n$
arguments:

$$\frac{X/Y \qquad (\cdots(Y|_1 Z_1)\cdots)|_n Z_n}{(\cdots(X|_1 Z_1)\cdots)|_n Z_n}\ {>}\mathbf{B}^n \qquad\qquad \frac{(\cdots(Y|_1 Z_1)\cdots)|_n Z_n \qquad X\backslash Y}{(\cdots(X|_1 Z_1)\cdots)|_n Z_n}\ {<}\mathbf{B}^n$$

Each transferred slash $|_k$ keeps its direction. A composition is
*harmonic* if the transferred slashes point the same way as the primary
slash and *crossed* if they point the other way. Harmonic composition
preserves the order that application alone would allow, as in the
derivation of the constituent *Jo likes* in *Jo likes and Mo hates beans*.
Crossed composition permutes it, and it is the source of analyses of
[cross-serial dependencies](https://en.wikipedia.org/wiki/Cross-serial_dependencies)
in Dutch ([Steedman, 1985](https://doi.org/10.2307/414385)).

`categorial` provides the harmonic rules. The signature below adds the
crossed rules in which all $n$ transferred slashes share the direction
opposite to that of the primary slash. At degree one these are

$$\frac{X/Y \qquad Y\backslash Z}{X\backslash Z}\ {>}\mathbf{B}_\times \qquad\qquad \frac{Y/Z \qquad X\backslash Y}{X/Z}\ {<}\mathbf{B}_\times$$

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

In substitution ($\mathbf{S}$), both functors seek an argument of category
$Z$ on the same side, and a single occurrence of $Z$ satisfies both
requirements:

$$\frac{(X/Y)/Z \qquad Y/Z}{X/Z}\ {>}\mathbf{S} \qquad\qquad \frac{Y\backslash Z \qquad (X\backslash Y)\backslash Z}{X\backslash Z}\ {<}\mathbf{S}$$

[Steedman (1987)](https://doi.org/10.1007/BF00134555) uses the rule to
analyze [parasitic gaps](https://en.wikipedia.org/wiki/Parasitic_gap), as in
*articles that Jo filed without reading*, where the extracted object is an
argument of both *filed* and *reading*. The
[chart tests](ccg/examples/combinators.qvr.md#independent-slash-directions)
vary the category sought by one of the functors to distinguish this analysis
from one in which only the secondary functor takes the argument.

Coordination combines two constituents of the same category around a
coordinator, yielding a constituent of that category:

$$\frac{X \qquad \mathit{conj} \qquad X}{X}\ \Phi$$

The identity requirement holds of the categories on either side of `Conj`,
whatever they are. A constituent that only composition can derive, such as
*Jo likes* with category $S/NP$, thus coordinates as freely as a noun phrase
does.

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

Nothing in the statement of $\mathbf{B}^n$ requires the transferred slashes
to agree with one another. Each can point in either direction independently
of the others, as in [Eisner (1996, §2, (4))](https://doi.org/10.3115/981863.981874),
so that $X/Y$ combines with $(Y/U)\backslash V$ to yield $(X/U)\backslash V$.
Of the $2^n$ assignments of directions at degree $n$, the two homogeneous
ones are already licensed by `Composition`. The rules added here thus
require at least two of the directions to differ, which ensures that the
chart counts a homogeneous instance once.

The finite schemata stop at degree three. The
[recursive chart](ccg/spines.qvr.md) determines the degree as it combines
two constituents and admits compositions of any degree that the chart depth
permits.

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

In crossed substitution, the slash taking the shared argument points in the
direction opposite to that of the primary's inner slash
([Eisner, 1996, §6, (16)](https://doi.org/10.3115/981863.981874)):

$$\frac{(X/Y)\backslash Z \qquad Y\backslash Z}{X\backslash Z}\ {>}\mathbf{S}_\times \qquad\qquad \frac{Y/Z \qquad (X\backslash Y)/Z}{X/Z}\ {<}\mathbf{S}_\times$$

The backward instance derives *filed without reading* from $VP/NP$ and
$(VP\backslash VP)/NP$.

Where $\mathbf{S}$ shares an argument between two functors, the D
combinator passes a function as an argument to another function. The
primary premise seeks an argument that is itself a functor $Y|_i Z$, and
the secondary premise maps a $W$ to a $Y$. Combining them changes what the
primary seeks from $Y|_i Z$ to $W|_i Z$:

$$\frac{X/(Y|_i Z) \qquad Y|_e W}{X|_e(W|_i Z)}\ {>}\mathbf{D} \qquad\qquad \frac{Y|_e W \qquad X\backslash(Y|_i Z)}{X|_e(W|_i Z)}\ {<}\mathbf{D}$$

The secondary slash $|_e$ determines the outer slash of the result, and the
embedded slash $|_i$ of the primary is retained. For each direction of the
primary functor, independently choosing $i$ and $e$ yields four instances.
[Hoyt and Baldridge (2008)](https://aclanthology.org/P08-1038/) derive the
rule within categorial type logic, and the
[modal rules](ccg/modal.qvr.md#d-and-type-raising) impose their conditions
on which slashes license each instance.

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

[Wittenburg (1987)](https://doi.org/10.3115/981175.981186) proposes to
avoid the semantically equivalent derivations that composition introduces by
replacing it with specialized *predictive* combinators, which apply only
where the result of a composition is sought. Suppose $Y/W$ and $W/Z$ occur
next to one another, and a third expression seeks the category $Y/Z$ that
ordinary composition would derive from the pair. Wittenburg's (9) and (11)
let that expression combine with one member of the pair directly:

$$\frac{X/(Y/Z) \qquad Y/W}{X/(W/Z)} \qquad\qquad \frac{W/Z \qquad X\backslash(Y/Z)}{X\backslash(Y/W)}$$

The first is the all-forward instance of D. The second is not the mirror
image of the first, since simply reversing the slashes would change the
category sought by the last word. It instead combines the functor with the
second member of the pair and leaves it seeking the first.

Wittenburg's rule (13) applies to a functor seeking a sentence that lacks an
argument $Z$. Combining the functor with a subject $NP$ leaves it seeking a
finite verb phrase $S\backslash NP$ that lacks the same $Z$:

$$\frac{X/(S/Z) \qquad NP}{X/((S\backslash NP)/Z)}$$

The [chart tests](ccg/examples/prediction.qvr.md) compare two grammars with
a common lexicon. Both inherit the category `NP` from `PredictiveInventory`,
but only the grammar extending `PredictiveSubject` allows this inference.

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

Wittenburg (1987, p. 78) considers prediction for forward composition of
degree one. We generalize the analysis to both directions of composition,
allowing the secondary functor to take a nonempty sequence Γ of arguments
whose slashes all point the same way.

Each row of the table specifies a pair that would compose to yield `YΓ`. The
two columns give the predictions made by a functor that seeks `YΓ` from the
left and from the right, respectively.

| Missing constituent | Prefix predicts | Suffix predicts |
| --- | --- | --- |
| `Y/W WΓ` | `X/(YΓ) Y/W ⇒ X/(WΓ)` | `WΓ X\(YΓ) ⇒ X\(Y/W)` |
| `WΓ Y\W` | `X/(YΓ) WΓ ⇒ X/(Y\W)` | `Y\W X\(YΓ) ⇒ X\(WΓ)` |

Each prediction rebrackets a particular instance of composition followed by
application. A grammar admitting both the prediction and ordinary
$\mathbf{B}$ can thus assign two analyses to the same sequence, as the
[proof counts](ccg/examples/prediction.qvr.md#reintroducing-ordinary-composition)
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

## Type raising, binary coordination, and punctuation

Type raising ($\mathbf{T}$) turns an argument into a functor over the
functors that seek it:

$$\frac{X}{T/(T\backslash X)}\ {>}\mathbf{T} \qquad\qquad \frac{X}{T\backslash(T/X)}\ {<}\mathbf{T}$$

Raising a subject $NP$ to $S/(S\backslash NP)$ lets it compose with a
transitive verb before the object arrives
([Dowty, 1988](https://doi.org/10.1007/978-94-015-6878-4_7)). Since the
rule applies to any $X$ and any target $T$, an unrestricted chart would
never finish raising. The signature thus makes raising conditional on a
marker `RaiseRight(X, T)` or `RaiseLeft(X, T)`, which names the source and
the target. The marker can occur in a lexical entry, or a grammar can
introduce it with a local rule that takes into account the features of the
source or the categories the grammar makes available.

For coordination, a grammar chooses between two analyses. The ternary rule
above combines all three expressions in a single step. In the binary
analysis of [Hockenmaier and Bisk (2010, §2)](https://aclanthology.org/C10-1053/),
the coordinator first combines with the right conjunct to form a
constituent, which `Pending` marks as still requiring a left conjunct:

$$\frac{\mathit{conj} \qquad X}{X[\mathit{conj}]} \qquad\qquad \frac{X \qquad X[\mathit{conj}]}{X}$$

A grammar that admitted both analyses would derive every coordination
twice.

For punctuation, the position of the mark determines which expression it
attaches to. An initial mark combines with the expression on its right and
a final mark with the one on its left, and in both cases the category of
that expression is unchanged.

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

## Generative capacity and parsing complexity

Which rules a grammar admits, and to what degree, bears on the class of
string languages it can generate. With application alone, the languages are
context-free, and so the grammar cannot generate the cross-serial
dependencies of Swiss German ([Shieber, 1985](https://doi.org/10.1007/BF00630917)).
[Vijay-Shanker and Weir (1994)](https://doi.org/10.1007/BF01191624) show
that CCG with composition of bounded degree generates exactly the languages
of [tree-adjoining grammar](https://en.wikipedia.org/wiki/Tree-adjoining_grammar),
[linear indexed grammar](https://en.wikipedia.org/wiki/Indexed_grammar#Linear_indexed_grammars),
and [head grammar](https://en.wikipedia.org/wiki/Head_grammar), which places
it among the
[mildly context-sensitive](https://en.wikipedia.org/wiki/Mildly_context-sensitive_grammar_formalism)
formalisms in the sense of [Joshi (1985)](https://doi.org/10.1017/CBO9780511597855.007).

Importantly, the formalism for which this equivalence holds lets each
grammar restrict the categories to which a rule applies.
[Kuhlmann, Koller, and Satta (2010)](https://aclanthology.org/P10-1055/)
show that a grammar which must use its rules without such restrictions
generates strictly fewer languages, and
[Kuhlmann, Koller, and Satta (2015)](https://doi.org/10.1162/COLI_a_00219)
show that versions of the formalism which confine all variation to the
lexicon remain strictly weaker in generative capacity than tree-adjoining
grammar. The
signatures here thus leave three choices to the grammar: (i) the maximum
degree, through a bound such as `Composition[n <= 2]`; (ii) the directions
of the transferred slashes; and (iii) restrictions on the premises, through
the modes of the [modal rules](ccg/modal.qvr.md) or the permission function
of the [proof checker](ccg/proof.qvr.md#licensing-a-binary-step). The
[derivation tests](ccg/examples/derivations.qvr.md#restricting-the-secondary-premise)
give a pair of strings over $\lbrace a, b, c \rbrace$ that a restriction on
the secondary premise separates.

The same choices bear on the cost of parsing. For a fixed grammar of bounded
degree, [Kuhlmann and Satta (2014)](https://doi.org/10.1162/tacl_a_00192)
give a parsing algorithm that runs in time $O(n^6)$ in the length $n$
of the input, and [Kuhlmann, Satta, and Jonsson (2018)](https://doi.org/10.1162/coli_a_00324)
show that the cost is exponential in the worst case once the size of the
grammar is counted as part of the input. The charts built from these
signatures do not attain the polynomial bound. An item stores a complete
category, and composition can derive categories with more arguments than
any lexical category has, so the number of items over a span is limited by
the `depth` of the deduction and not by a polynomial in $n$. A grammar that
bounds the degree and the arity of its categories keeps that number small in
practice, though we make no claim beyond this.

The remaining modules refine the rules given here. The
[category operations](ccg/rules.qvr.md) check a single combination outside a
chart, and the [normal-form module](ccg/normal_form.qvr.md) reduces the
number of derivations that composition makes available. The
[proof checker](ccg/proof.qvr.md) and the
[dependency analysis](ccg/dependencies.qvr.md) operate on one derivation at
a time. [Multiset-CCG](ccg/multiset.qvr.md) changes how a functor selects
its arguments, and the [O-CCG signatures](ccg/openccg.qvr.md) add slash
types that prefer a direction.

## References

- Bar-Hillel, Y. (1953). A quasi-arithmetical notation for syntactic description. *Language*, 29(1), 47–58. [doi:10.2307/410452](https://doi.org/10.2307/410452)
- Dowty, D. (1988). Type raising, functional composition, and non-constituent conjunction. In R. T. Oehrle, E. Bach, & D. Wheeler (Eds.), *Categorial grammars and natural language structures* (pp. 153–197). Springer. [doi:10.1007/978-94-015-6878-4_7](https://doi.org/10.1007/978-94-015-6878-4_7)
- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Hockenmaier, J., & Bisk, Y. (2010). Normal-form parsing for combinatory categorial grammars with generalized composition and type-raising. *Proceedings of the 23rd International Conference on Computational Linguistics (Coling 2010)*, 465–473. [aclanthology.org/C10-1053](https://aclanthology.org/C10-1053/)
- Hoyt, F., & Baldridge, J. (2008). A logical basis for the D combinator and normal form in CCG. *Proceedings of ACL-08: HLT*, 326–334. [aclanthology.org/P08-1038](https://aclanthology.org/P08-1038/)
- Joshi, A. K. (1985). Tree adjoining grammars: How much context-sensitivity is required to provide reasonable structural descriptions? In D. R. Dowty, L. Karttunen, & A. M. Zwicky (Eds.), *Natural language parsing* (pp. 206–250). Cambridge University Press. [doi:10.1017/CBO9780511597855.007](https://doi.org/10.1017/CBO9780511597855.007)
- Kuhlmann, M., Koller, A., & Satta, G. (2010). The importance of rule restrictions in CCG. *Proceedings of the 48th Annual Meeting of the Association for Computational Linguistics*, 534–543. [aclanthology.org/P10-1055](https://aclanthology.org/P10-1055/)
- Kuhlmann, M., Koller, A., & Satta, G. (2015). Lexicalization and generative power in CCG. *Computational Linguistics*, 41(2), 215–247. [doi:10.1162/COLI_a_00219](https://doi.org/10.1162/COLI_a_00219)
- Kuhlmann, M., & Satta, G. (2014). A new parsing algorithm for combinatory categorial grammar. *Transactions of the Association for Computational Linguistics*, 2, 405–418. [doi:10.1162/tacl_a_00192](https://doi.org/10.1162/tacl_a_00192)
- Kuhlmann, M., Satta, G., & Jonsson, P. (2018). On the complexity of CCG parsing. *Computational Linguistics*, 44(3), 447–482. [doi:10.1162/coli_a_00324](https://doi.org/10.1162/coli_a_00324)
- Shieber, S. M. (1985). Evidence against the context-freeness of natural language. *Linguistics and Philosophy*, 8(3), 333–343. [doi:10.1007/BF00630917](https://doi.org/10.1007/BF00630917)
- Shieber, S. M., Schabes, Y., & Pereira, F. C. N. (1995). Principles and implementation of deductive parsing. *The Journal of Logic Programming*, 24(1–2), 3–36. [doi:10.1016/0743-1066(95)00035-I](https://doi.org/10.1016/0743-1066(95)00035-I)
- Steedman, M. (1985). Dependency and coördination in the grammar of Dutch and English. *Language*, 61(3), 523–568. [doi:10.2307/414385](https://doi.org/10.2307/414385)
- Steedman, M. (1987). Combinatory grammars and parasitic gaps. *Natural Language and Linguistic Theory*, 5(3), 403–439. [doi:10.1007/BF00134555](https://doi.org/10.1007/BF00134555)
- Steedman, M. (2000). *The syntactic process*. MIT Press. [doi:10.7551/mitpress/6591.001.0001](https://doi.org/10.7551/mitpress/6591.001.0001)
- Steedman, M., & Baldridge, J. (2011). Combinatory categorial grammar. In R. D. Borsley & K. Börjars (Eds.), *Non-transformational syntax: Formal and explicit models of grammar* (pp. 181–224). Wiley-Blackwell. [doi:10.1002/9781444395037.ch5](https://doi.org/10.1002/9781444395037.ch5)
- Vijay-Shanker, K., & Weir, D. J. (1994). The equivalence of four extensions of context-free grammars. *Mathematical Systems Theory*, 27(6), 511–546. [doi:10.1007/BF01191624](https://doi.org/10.1007/BF01191624)
- Wittenburg, K. (1987). Predictive combinators: A method for efficient processing of combinatory categorial grammars. *25th Annual Meeting of the Association for Computational Linguistics*, 73–80. [doi:10.3115/981175.981186](https://doi.org/10.3115/981175.981186)
