# Combinatory categorial grammar

Suppose a grammar allows a bare noun to occur wherever a noun phrase can
occur. What additional derivations does this assumption license, and how much
weight does the grammar assign to the best one? In [a grammar that extends
the library](ccg/examples/extensions.qvr.md), we add a rule taking a bare
noun to a noun phrase and use the same lexical entries to count proofs and to
find the best log weight. [The two word-order
grammars](ccg/examples/word_order.qvr.md) illustrate how to vary the
combinators while holding the lexicon fixed.

## Which rules can a grammar inherit?

Each row pairs an inventory of rules with a grammar that uses them. For
instance, if the question concerns which argument a transitive verb can
combine with first, the Multiset-CCG grammars let us vary that choice
independently of the order in which the arguments occur. In the table, B
stands for composition and S for substitution.

| Chart module | Rule inventory and primary source | Executable contrast |
| --- | --- | --- |
| [`ccg`](ccg.qvr.md) | Application, harmonic and crossed B and S, mixed B through degree three, D, raising, coordination, and punctuation. [Eisner 1996, (4), (16)](https://aclanthology.org/P96-1011/) and [Hockenmaier and Bisk 2010, §2](https://aclanthology.org/C10-1053/) | [Independent slash directions, shared arguments, and binary coordination](ccg/examples/combinators.qvr.md) |
| [`ccg.PredictiveComposition`](ccg.qvr.md) | Forward and backward prediction with an optional subject schema and a bounded extension for both directions of B. [Wittenburg 1987, (9), (11), (13)](https://aclanthology.org/P87-1011/) | [Which pair combines first?](ccg/examples/prediction.qvr.md) |
| [`ccg.spines`](ccg/spines.qvr.md) | Recursive B with mixed directions and an iterated lift for D, each with a marked variant. [Eisner 1996, (4)](https://aclanthology.org/P96-1011/) and [Hoyt and Baldridge 2008, (41)](https://aclanthology.org/P08-1038/) | [Four arguments and two lifts](ccg/examples/deeper.qvr.md) |
| [`ccg.modal`](ccg/modal.qvr.md) | Four slash modes, B through degree two, D, raising, and [OpenCCG substitution](https://github.com/OpenCCG/openccg/blob/9968e814a490975b9570f5184730f41e4ab1e64e/src/opennlp/ccg/grammar/AbstractSubstitutionRule.java#L65-L85). [Baldridge and Kruijff 2003, §4](https://aclanthology.org/E03-1036/) and [Hoyt and Baldridge 2008, (26)–(27)](https://aclanthology.org/P08-1038/) | [Changing one permission at a time](ccg/examples/combinators.qvr.md) |
| [`ccg.openccg`](ccg/openccg.qvr.md) | Eight modes, active and inert slashes, uniform B at a finite or unrestricted degree, and optional implementation-specific S. [Kuhlmann, Koller and Satta 2015, §4.1, Figures 14–15](https://aclanthology.org/J15-2002/) | [A counterexample to prefix closure](ccg/examples/directional.qvr.md) and [directional substitution](ccg/examples/opensubstitution.qvr.md) |
| [`ccg.normal_form`](ccg/normal_form.qvr.md) | Direction-sensitive histories through degree three and a degree-sensitive alternative at bound two. [Eisner 1996, (7)–(11)](https://aclanthology.org/P96-1011/) and [Hockenmaier and Bisk 2010, §4.1](https://aclanthology.org/C10-1053/) | [A proof lost under the direction-only filter](ccg/examples/extensions.qvr.md) |
| [`ccg.multiset`](ccg/multiset.qvr.md) | Application to any compatible argument within the specified bounds, with composition optionally transferring the outstanding arguments. [Hoffman 1995, (6)–(8), §5.2](https://aclanthology.org/E95-1034/) | [Six transitive orders and a dependency across a clause boundary](ccg/examples/word_order.qvr.md) |
| [`ccg.semantics`](ccg/semantics.qvr.md) | Application and homogeneous B through degree three with lambda terms. [Eisner 1996, §2](https://aclanthology.org/P96-1011/) | [Binding, argument order, and capture avoidance](ccg/examples/derivations.qvr.md) |

## Checking a particular proof

To determine whether a particular pair of categories can combine, use the
[category operations](ccg/rules.qvr.md). To check an entire derivation
against a lexical assignment, use the [proof checker](ccg/proof.qvr.md). Both
allow us to vary the degree of composition or the classification of a [mixed
spine](ccg/examples/conformance.qvr.md) without enumerating parses.

The [proof examples](ccg/examples/derivations.qvr.md) compare the two word
orders in [Kuhlmann, Koller and Satta (2010), §2.5, Figure
2](https://aclanthology.org/P10-1055/). In the [scrambling
examples](ccg/examples/scrambling.qvr.md), an analysis must satisfy the
requirements of both the predicate's argument structure and the ordering
categories.

Where a finite schema and a recursive rule license the same combination,
inheriting both can count the same proof twice. Choose one formulation for
each rule. The recursive signatures allow the degree to vary freely, though
the chart depth still limits the size of the categories and intermediate
items a grammar can represent. The [deeper
examples](ccg/examples/deeper.qvr.md) show how to set the iteration tolerance
when counting proofs.

In the four-mode calculus, composition checks both participating slashes,
while substitution checks all three. Refer to the indexed instances when
naming a generated rule.

A lexical marker for type raising is itself a category in the chart. Unless
the grammar restricts coordination or punctuation, either can thus apply
before or after raising.

## Scope and verification

In iterating D, we lift a single secondary slash over the arguments embedded
in the primary functor's argument. We require each embedded slash to license
the corresponding lift. This is a choice about how to extend the
single-argument rules.

Even with the four modes common to both inventories, the four-mode and
eight-mode analyses can yield different results. The four-mode rules
specialize the participating mode in composition. O-CCG preserves the mode of
each transferred slash but can change its activity. This property of a slash
is distinct from the `Inert` restriction on the derivational history of a
constituent.

The comparison is limited to the variants in the table. The package does not
reconstruct type-logical proofs or infer a discourse model, and the
directional calculus omits OpenCCG's set and dollar arguments. The predictive
rules cover particular reassociations. Generating predictions for arbitrary
rules and finding a globally canonical parse under arbitrary rule
restrictions remain outside the scope of the package.

The [independent tests](checks/test_ccg_formalisms.py) compare
the modal rules with 144 expected inferences. For four transferred arguments,
they check 96 choices of direction across B and D. For two lifts, they check
64 combinations of directions and secondary modes.

In O-CCG, the tests vary the mode of each input slash over the eight types,
vary the activity of the secondary slash, and compare three bounds on degree.
Further tests cover substitution and the four ways of predicting B.

Run the following commands from the package directory with Python 3.14 or
later. The `layers` extra allows Quivers to resolve `categorial` and
`grammar` on atproto.

```sh
python -m pip install 'quivers[layers]>=0.87' pytest
qvr lock
qvr fetch
qvr build --offline
qvr test .
python -m pytest -q checks/test_ccg_formalisms.py
```
