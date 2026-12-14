# Combinatory categorial grammar

`ccg` provides [combinatory categorial grammar](https://ncatlab.org/nlab/show/combinatory+categorial+grammar)
(CCG) for QVR. In CCG, a lexicon assigns each word a category such as
$(S\backslash NP)/NP$, and a small inventory of combinatory rules determines
how adjacent categories combine
([Steedman, 2000](https://doi.org/10.7551/mitpress/6591.001.0001)). The
central rules are application, composition ($\mathbf{B}$), type raising
($\mathbf{T}$), and substitution ($\mathbf{S}$):

$$\frac{X/Y \qquad Y}{X}\ {>} \qquad \frac{X/Y \qquad Y/Z}{X/Z}\ {>}\mathbf{B} \qquad \frac{X}{T/(T\backslash X)}\ {>}\mathbf{T} \qquad \frac{(X/Y)/Z \qquad Y/Z}{X/Z}\ {>}\mathbf{S}$$

Analyses stated in CCG tend to differ less in their lexicons than in which
rules they admit, to what degree, and under what restrictions. The package
thus provides each rule as a deduction signature that a grammar selects and
bounds independently, so that we can keep a lexicon fixed while varying
which combinators apply, which normal forms the grammar admits, or how
derivations are weighted.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later. Run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.87'
qvr add ccg
```

Quivers resolves `ccg` through its default atproto index. See the
[package guide](https://quivers.dev/reference/qvr/packages/) for version
constraints and lockfiles.

## Writing a grammar

Start with [the example that adds a rule and a lexicon](ccg/examples/extensions.qvr.md).
It inherits rules from [`ccg`](ccg.qvr.md), adds a rule licensing bare nouns
as noun phrases, and uses the same lexicon to count derivations and to find
the highest log weight. It also shows how to restrict type raising to
particular lexical entries.

The package has three layers, which answer different questions about a
grammar.

1. **Chart signatures** determine which strings a grammar derives and with
   what weight. The [main chart](ccg.qvr.md) includes application,
   composition, substitution, the D combinator, and rules for type raising,
   coordination, and punctuation. Choose
   [recursive composition](ccg/spines.qvr.md) for longer argument spines,
   the [four-mode calculus](ccg/modal.qvr.md) or the
   [O-CCG rules](ccg/openccg.qvr.md) to restrict which slashes participate
   in a combinator, and [Multiset-CCG](ccg/multiset.qvr.md) to allow a
   functor to select from its outstanding arguments. The
   [semantic signatures](ccg/semantics.qvr.md) build a lambda term alongside
   each category, and the [normal-form signatures](ccg/normal_form.qvr.md)
   remove derivations that differ only in bracketing.
2. **Operations on categories and terms** check a single combination
   outside a chart. Use the [category operations](ccg/rules.qvr.md) to
   compute what a rule derives from two categories and the
   [semantic operations](ccg/semantics.qvr.md#applying-a-rule-directly-to-terms)
   to compose the corresponding lambda terms.
3. **Operations on derivations** check one explicit proof against a
   lexical assignment. The [proof checker](ccg/proof.qvr.md) derives its
   sign, the [proof inspector](ccg/proof.qvr.md#inspecting-a-proof) recovers
   the judgment at each step or locates the first rejected inference, and
   the [dependency analysis](ccg/dependencies.qvr.md) lists which word fills
   which argument position of which other word and tests whether two proofs
   are spuriously ambiguous.

The [root module](ccg.qvr.md#generative-capacity-and-parsing-complexity)
relates the choice of rules and bounds to the generative capacity of the
resulting grammar, and [REFERENCES.md](REFERENCES.md) lists the literature
the modules draw on.

## Examples

Each example fixes a lexicon or a proof and varies one property of the
grammar.

| Example | Question |
| --- | --- |
| [extensions](ccg/examples/extensions.qvr.md) | How do we add a lexicon, a local rule, and a semiring? |
| [combinators](ccg/examples/combinators.qvr.md) | Which category does each combinator derive in a chart? |
| [conformance](ccg/examples/conformance.qvr.md) | Which single change to a pair of categories blocks a rule? |
| [deeper](ccg/examples/deeper.qvr.md) | How do we compose at a degree beyond the finite schemata? |
| [prediction](ccg/examples/prediction.qvr.md) | Which pair combines first under predictive composition? |
| [derivations](ccg/examples/derivations.qvr.md) | What does an explicit proof establish? |
| [inspection](ccg/examples/inspection.qvr.md) | What is derived at each step, and where does a proof fail? |
| [dependencies](ccg/examples/dependencies.qvr.md) | Which word fills which argument? |
| [directional](ccg/examples/directional.qvr.md) | When does a slash become inert? |
| [opensubstitution](ccg/examples/opensubstitution.qvr.md) | How does substitution treat directional slash types? |
| [word_order](ccg/examples/word_order.qvr.md) | Which scrambled orders require composition? |
| [scrambling](ccg/examples/scrambling.qvr.md) | Do scrambled orders share an interpretation? |

## Run the examples and tests

From this repository's root, run the following commands. Quivers reads the
`.qvr.md` files directly. The examples include the lexical entries they use.

```sh
qvr lock
qvr fetch
qvr build --offline
qvr test ccg/examples/extensions.qvr.md
qvr test .
python -m pip install pytest
python -m pytest -q checks
```

## License

[MIT](LICENSE)
