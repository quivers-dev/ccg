"""Compare CCG charts with independently enumerated combinator instances."""

from __future__ import annotations

from itertools import product
from pathlib import Path

import torch

from quivers.dsl import load_deduction
from quivers.stochastic.agenda import DeductionSystem, instantiate
from quivers.testing.runner import run_paths

from ._grammar_roots import module_roots

_ROOTS = module_roots("ccg")
_CCG = _ROOTS[0] / "ccg" / "examples"


# Each row of (26) and (27) gives the primary's outer and inner slashes,
# the secondary slash, and the outer and inner slashes of the result.
_D_RULES = (
    ("Rh", "Rh", "Rh", "Rh", "Rh"),
    ("Rx", "Rx", "Lx", "Lx", "Rx"),
    ("Rh", "Lx", "R.", "Rh", "Lx"),
    ("Rx", "Lh", "L.", "Lx", "Lh"),
    ("Lh", "Lh", "Lh", "Lh", "Lh"),
    ("Lx", "Lx", "Rx", "Rx", "Lx"),
    ("Lh", "Rx", "L.", "Lh", "Rx"),
    ("Lx", "Rh", "R.", "Rx", "Rh"),
)


def _modal_table() -> list[str]:
    """Vary both slash modes in the rules of Baldridge and Kruijff (2003), §4."""
    cases = ['test "all 32 binary modality choices" =']
    modes = ("*", "diamond", "cross", ".")
    for crossed, primary, secondary in product((False, True), modes, modes):
        mode = "cross" if crossed else "diamond"
        allowed = {mode, "."}
        expected = (
            f'D.Some(C.Restricted("{mode}"))'
            if {primary, secondary} <= allowed
            else "D.None"
        )
        cases.append(
            f'    expect M.result_mode(C.Restricted("{primary}"), '
            f'C.Restricted("{secondary}"), {str(crossed).lower()}) == {expected}'
        )
    return cases


def _slash(code: str, result: str, argument: str) -> str:
    side = {"R": "Forward", "L": "Backward"}[code[0]]
    mode = {"h": "diamond", "x": "cross", ".": "."}[code[1]]
    return f'C.{side}(C.Restricted("{mode}"), {result}, {argument})'


def _d_table() -> list[str]:
    """Transcribe all eight instances in Hoyt and Baldridge (2008), (26–27)."""
    cases = [
        'test "the eight D rules, in primary and secondary order" =',
        *(f'    let {name} = C.Atom("{name}")' for name in "xyzw"),
    ]
    for outer, inner, other, out, inside in _D_RULES:
        side = "Right" if outer[0] == "R" else "Left"
        primary = _slash(outer, "x", _slash(inner, "y", "z"))
        secondary = _slash(other, "y", "w")
        result = _slash(out, "x", _slash(inside, "w", "z"))
        cases.append(
            f"    expect R.distribute(C.{side}, {primary}, {secondary}) "
            f"== D.Some({result})"
        )
    return cases


def test_ccg_multimodal_rule_tables(tmp_path: Path) -> None:
    """Check each table independently of how the grammar classifies the rule."""
    target = tmp_path / "tables.qvr.md"
    target.write_text(
        "\n".join(
            [
                "```qvr",
                "import categorial as C",
                "import ccg.modal as M",
                "import ccg.rules as R",
                "import std.data as D",
                "",
                *_modal_table(),
                "",
                *_d_table(),
                "```",
                "",
            ]
        ),
        encoding="utf-8",
    )
    report = run_paths([target], roots=(*_ROOTS, tmp_path))
    assert report.ok, report.modules[0].to_data()
    assert report.counts()["passed"] == 2


def _marked(code: str, result: object, argument: object) -> tuple[object, ...]:
    """Represent a marked slash in an independently constructed agenda item."""
    direction = {"R": "ModeFwd", "L": "ModeBwd"}[code[0]]
    mode = {"h": "Harmonic", "x": "Crossed", ".": "Free", "*": "Star"}[code[1]]
    return direction, ("atom", mode), result, argument


def _variants(code: str) -> tuple[str, ...]:
    """A free slash licenses both harmonic and crossed combination."""
    return (code,) if code[1] == "." else (code, code[0] + ".")


def test_ccg_chart_expands_the_published_modal_rules_exactly_once() -> None:
    """Compare ordered premises and conclusions with an independent enumeration."""
    chart = load_deduction(_CCG / "combinators.qvr.md", "Modes", roots=_ROOTS)
    binding: dict[str, object] = {k: k.lower() for k in "XYZWT"}
    binding.update(I=0, K=1, J=2, M=("atom", "Star"))
    actual = [
        tuple(instantiate(item, binding) for item in (*rule.premises, rule.conclusion))
        for rule in chart.rules
    ]
    expected: set[tuple[object, ...]] = set()

    def add(d: str, primary: object, secondary: object, result: object) -> None:
        left, right = (primary, secondary) if d == "R" else (secondary, primary)
        expected.add(
            (("span", 0, 1, left), ("span", 1, 2, right), ("span", 0, 2, result))
        )

    for d, mode in product("RL", "hx.*"):
        add(d, _marked(d + mode, "x", "y"), "y", "x")
        other = "L" if d == "R" else "R"
        raised = _marked(d + mode, "t", _marked(other + mode, "t", "x"))
        head = "LiftRight" if d == "R" else "LiftLeft"
        marker = (head, raised[1], "x", "t")
        expected.add((("span", 0, 2, marker), ("span", 0, 2, raised)))

    for first, second in product("RL", repeat=2):
        permission = "h" if first == second else "x"
        for p, q in product(
            _variants(first + permission), _variants(second + permission)
        ):
            primary = _marked(p, "x", "y")
            secondary = _marked(q, "y", "z")
            result = _marked(second + permission, "x", "z")
            add(first, primary, secondary, result)
            for outside in ("R*", "L*"):
                add(
                    first,
                    primary,
                    _marked(outside, secondary, "w"),
                    _marked(outside, result, "w"),
                )

    # OpenCCG checks all three slashes in substitution but preserves the
    # primary's outer slash even when the rule could specialize its mode.
    for first, second in product("RL", repeat=2):
        mode = "h" if first == second else "x"
        for outer, inner, other in product(
            _variants(second + mode), _variants(first + mode), _variants(second + mode)
        ):
            add(
                first,
                _marked(outer, _marked(inner, "x", "y"), "z"),
                _marked(other, "y", "z"),
                _marked(outer, "x", "z"),
            )

    for outer, inner, other, out, inside in _D_RULES:
        for a, b, c in product(_variants(outer), _variants(inner), _variants(other)):
            add(
                outer[0],
                _marked(a, "x", _marked(b, "y", "z")),
                _marked(c, "y", "w"),
                _marked(out, "x", _marked(inside, "w", "z")),
            )
    assert len(expected) == 8 + 8 + 16 + 32 + 32 + 48
    assert len(actual) == len(expected)
    assert set(actual) == expected


def _constituents(
    grammar: DeductionSystem, direction: str, primary: object, secondary: object
) -> dict[object, float]:
    """Count the proofs of each constituent spanning both input words."""
    left, right = (primary, secondary) if direction == "R" else (secondary, primary)
    one = torch.tensor(1.0)
    chart = grammar.run(
        [],
        extra_axioms=[
            (("span", 0, 1, left), one),
            (("span", 1, 2, right), one),
        ],
    ).chart
    return {
        item[3]: float(weight)
        for item, weight in chart.items()
        if item[:3] == ("span", 0, 2)
    }


def test_recursive_ccg_charts_preserve_all_four_argument_spines() -> None:
    """Compare two-word chart closures with direct category substitution.

    Building each category from the result outward makes the comparison
    independent of the chart's stack operations. Distinct arguments let us
    detect a reversal even when the two slashes point in the same direction.
    """
    source = _CCG / "deeper.qvr.md"
    compose = load_deduction(source, "Deep", roots=_ROOTS)
    lift = load_deduction(source, "Lift", roots=_ROOTS)
    x, y, w = (("atom", name) for name in ("A", "B", "T"))
    directions = ("Fwd", "Bwd")

    def spine(head: tuple[str, str], slashes: tuple[str, ...]) -> tuple[object, ...]:
        result: tuple[object, ...] = head
        for edge, name in zip(slashes, ("U", "V", "a", "b"), strict=True):
            result = edge, result, ("atom", name)
        return result

    for slashes in product(directions, repeat=4):
        for outer in directions:
            direction = "R" if outer == "Fwd" else "L"
            actual = _constituents(compose, direction, (outer, x, y), spine(y, slashes))
            assert actual == {spine(x, slashes): 1.0}
            for edge in directions:
                actual = _constituents(
                    lift, direction, (outer, x, spine(y, slashes)), (edge, y, w)
                )
                assert actual == {(edge, x, spine(w, slashes)): 1.0}


def test_iterated_modal_lift_checks_every_embedded_slash() -> None:
    """Check whether the secondary slash meets all three requirements.

    The two table tests check the published rules for a single lift. Here
    the predictions depend on how the library iterates that operation.
    """
    grammar = load_deduction(_CCG / "deeper.qvr.md", "Marked", roots=_ROOTS)
    x, y, w, u, v = (("atom", name) for name in ("A", "B", "T", "U", "V"))
    for outer, first, second, edge in product("RL", repeat=4):
        primary = _marked(
            outer + ".", x, _marked(second + ".", _marked(first + ".", y, u), v)
        )
        required = tuple("h" if d == edge else "x" for d in (outer, first, second))
        a, b, c = required
        target = _marked(edge + a, x, _marked(second + c, _marked(first + b, w, u), v))
        for mode in "hx.*":
            secondary = _marked(edge + mode, y, w)
            actual = _constituents(grammar, outer, primary, secondary)
            allows = mode == "." or set(required) == {mode}
            assert actual == ({target: 1.0} if allows else {}), (primary, secondary)


# Figure 14 of Kuhlmann, Koller and Satta (2015), transcribed by row.
_OPEN_MODES = (
    "Star",
    "Harmonic",
    "Crossed",
    "CrossLeft",
    "CrossRight",
    "FreeLeft",
    "FreeRight",
    "Free",
)
_HARMONIC = {"Harmonic", "FreeLeft", "FreeRight", "Free"}
_CROSSED = {"Crossed", "CrossLeft", "CrossRight", "FreeLeft", "FreeRight", "Free"}


def _open_slash(
    side: str, mode: str, result: object, argument: object, status: str = "Active"
) -> tuple[object, ...]:
    direction = {"R": "ModeFwd", "L": "ModeBwd"}[side]
    return direction, ("Mark", ("atom", status), ("atom", mode)), result, argument


def test_eight_mode_rules_match_direction_and_activity_tables() -> None:
    """Check 512 pairs for composition and 32 for application."""
    grammar = load_deduction(_CCG / "directional.qvr.md", "Two", roots=_ROOTS)
    x, y, z = (("atom", name) for name in ("A", "B", "U"))
    sides = ("R", "L")
    status = ("Active", "Inert")
    contrary = {"R": {"CrossLeft", "FreeLeft"}, "L": {"CrossRight", "FreeRight"}}
    for d, p, a in product(sides, _OPEN_MODES, status):
        primary = _open_slash(d, p, x, y, a)
        actual = _constituents(grammar, d, primary, y)
        assert actual == ({x: 1.0} if a == "Active" else {}), primary
    for d, e, p, q, a in product(sides, sides, _OPEN_MODES, _OPEN_MODES, status):
        primary = _open_slash(d, p, x, y)
        secondary = _open_slash(e, q, y, z, a)
        permitted = _HARMONIC if d == e else _CROSSED
        contrary_type = p in contrary[d] or q in contrary[e]
        resulting_status = "Inert" if d != e and contrary_type else a
        target = _open_slash(e, q, x, z, resulting_status)
        expected = {target: 1.0} if {p, q} <= permitted else {}
        assert _constituents(grammar, d, primary, secondary) == expected, (
            primary,
            secondary,
        )


def test_predictive_schemata_preserve_each_missing_category() -> None:
    """Reconstruct the four local reassociations with both slash directions."""
    grammar = load_deduction(_CCG / "prediction.qvr.md", "Generalized", roots=_ROOTS)
    x, y, w, u, v = (("atom", name) for name in ("S", "Y", "W", "U", "V"))
    for edge, degree in product(("Fwd", "Bwd"), (1, 2)):
        yg: tuple[object, ...] = y
        wg: tuple[object, ...] = w
        for argument in (u, v)[:degree]:
            yg = edge, yg, argument
            wg = edge, wg, argument
        prefix, suffix = ("Fwd", x, yg), ("Bwd", x, yg)
        forward, backward = ("Fwd", y, w), ("Bwd", y, w)
        for side, consumer, neighbor, expected in (
            ("R", prefix, forward, ("Fwd", x, wg)),
            ("L", suffix, backward, ("Bwd", x, wg)),
            ("R", prefix, wg, ("Fwd", x, backward)),
            ("L", suffix, wg, ("Bwd", x, forward)),
        ):
            actual = _constituents(grammar, side, consumer, neighbor)
            assert actual.get(expected) == 1.0, (consumer, neighbor)


def test_degree_bound_and_mixed_spines_in_openccg(tmp_path: Path) -> None:
    """Vary the bound in three grammars and inspect each two-word result."""
    path = tmp_path / "bounds.qvr.md"
    x, y, z = (("atom", name) for name in ("A", "B", "U"))
    p = _open_slash("R", "Free", x, y)
    for name, maximum in (("One", 1), ("Two", 2), ("AnyDegree", 4)):
        rules = (
            "O.Unbounded" if name == "AnyDegree" else f"O.Composition[n <= {maximum}]"
        )
        path.write_text(
            "\n".join(
                [
                    "```qvr",
                    "import ccg.openccg as O",
                    "import std.semiring",
                    "object Token : FinSet 8",
                    f"deduction {name}[W = std.semiring.Counting] : Token -> Token "
                    "[start=S, depth=16, tolerance=0.0]",
                    f"    extends {rules}",
                    "    atoms A, B, U",
                    "```",
                    "",
                ]
            ),
            encoding="utf-8",
        )
        grammar = load_deduction(path, name, roots=(*_ROOTS, tmp_path))
        for degree in range(1, 5):
            for directions in product("RL", repeat=degree):
                premise: tuple[object, ...] = y
                result: tuple[object, ...] = x
                for direction in directions:
                    premise = _open_slash(direction, "Free", premise, z)
                    result = _open_slash(direction, "Free", result, z)
                licensed = len(set(directions)) == 1 and degree <= maximum
                actual = _constituents(grammar, "R", p, premise)
                assert actual == ({result: 1.0} if licensed else {}), (name, premise)


def test_openccg_substitution_checks_each_mode_and_the_inner_activity() -> None:
    """Check the lexical-to-rule order in SlashMode.modesMatch, including <x."""
    grammar = load_deduction(_CCG / "opensubstitution.qvr.md", "Share", roots=_ROOTS)
    for words, count in (
        (["s", "right", "same"], 1),
        (["s", "right", "active"], 0),
        (["s", "left", "same"], 0),
        (["off", "right", "same"], 0),
    ):
        assert grammar(words).goal_weight().item() == count, words
    x, y, z = (("atom", name) for name in ("A", "B", "U"))
    for d, e in product(("L", "R"), repeat=2):
        # Change one of the three modes at a time, holding the others free.
        allowed = _HARMONIC if d == e else _CROSSED - {"CrossLeft"}
        for position, mode in product(range(3), _OPEN_MODES):
            slots = ["Free"] * 3
            slots[position] = mode
            p, q, r = slots
            primary = _open_slash(e, p, _open_slash(d, q, x, y), z)
            secondary = _open_slash(e, r, y, z)
            target = _open_slash(e, p, x, z)
            expected = {target: 1.0} if mode in allowed else {}
            assert _constituents(grammar, d, primary, secondary) == expected, (
                d,
                e,
                slots,
            )
        for a, b, c in product(("Active", "Inert"), repeat=3):
            primary = _open_slash(e, "Free", _open_slash(d, "Free", x, y, b), z, a)
            secondary = _open_slash(e, "Free", y, z, c)
            target = _open_slash(e, "Free", x, z, a)
            expected = {target: 1.0} if b == "Active" else {}
            assert _constituents(grammar, d, primary, secondary) == expected
