# Combinatory categorial grammar

`ccg` provides deduction signatures for combinatory categorial grammar (CCG)
in QVR. We can keep a lexicon fixed while varying which combinators apply,
which normal forms the grammar admits, or how derivations are weighted.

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
It inherits rules from [`ccg`](ccg.qvr.md), adds a rule licensing bare nouns as
noun phrases, and uses the same lexicon to count derivations and find the
highest log weight. It also shows how to restrict type raising to particular
lexical entries.

The main chart includes application, composition, substitution, and rules for
type raising, coordination, and punctuation. Choose
[recursive composition](ccg/spines.qvr.md) for longer argument spines, the
[four-mode calculus](ccg/modal.qvr.md) or [OpenCCG rules](ccg/openccg.qvr.md) to
restrict which slashes participate in a combinator, and
[Multiset-CCG](ccg/multiset.qvr.md) to allow a functor to select from its
outstanding arguments.

Use the [category operations](ccg/rules.qvr.md) to check a single combination,
the [proof checker](ccg/proof.qvr.md) to check a derivation against its lexicon,
and the [semantic operations](ccg/semantics.qvr.md) to compose lambda terms.
The [normal-form module](ccg/normal_form.qvr.md) specifies which histories its
filters track. For chart bounds and the scope of particular rule inventories,
see the linked modules.

Use [the proof inspector](ccg/proof.qvr.md#inspecting-a-proof) to recover the judgments in a checked derivation or locate the first rejected inference.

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
