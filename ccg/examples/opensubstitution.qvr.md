# Substitution with directional slashes

Which of the three slashes involved in substitution has to be active? In the
[implementation-specific extension](../openccg.qvr.md), substitution can
apply to `s` even though its outer slash is inert. Both its inner slash and
the secondary slash admit crossed combination, and the inner slash is active.

The entry for `off` differs from that for `s` only in the activity of the
inner slash. Replacing `right` with `left` changes the secondary mode to
`CrossLeft`, allowing us to test the asymmetry in OpenCCG's mode matcher
independently of activity.

```qvr
import ccg.openccg as O
import std.semiring

object Word : FinSet 12

deduction signature Cases
    extends O.Substitution
    atoms A, B, U

lexicon Probes for Cases
    atoms a, b, c
    "s" : ModeBwd(Mark(Inert, FreeLeft), ModeFwd(Mark(Active, CrossRight), A, B), U) = a
    "off" : ModeBwd(Mark(Inert, FreeLeft), ModeFwd(Mark(Inert, CrossRight), A, B), U) = a
    "right" : ModeBwd(Mark(Inert, CrossRight), B, U) = b
    "left" : ModeBwd(Mark(Inert, CrossLeft), B, U) = b
    "same" : ModeBwd(Mark(Active, Star), S, ModeBwd(Mark(Inert, FreeLeft), A, U)) = c
    "active" : ModeBwd(Mark(Active, Star), S, ModeBwd(Mark(Active, FreeLeft), A, U)) = c
```

## Does composition change the result?

Both `same` and `active` require a category whose outer slash is backward and
bears the mode `FreeLeft`. Since they differ only in the activity they
require of this slash, the choice of final word tells us whether substitution
has preserved the activity of the primary's outer slash.

The [proof counts](../../checks/test_ccg_formalisms.py) for
`Share` give one derivation of *s right same* and zero for each of the other
three strings. Does allowing composition of arbitrary degree admit any of the
other three? To test for the existence of a derivation, we keep the lexicon
fixed and change the semiring to Boolean.

```qvr
deduction Share[W = std.semiring.Counting] : Word -> Word [start=S, depth=12]
    extends Cases
    lexicon Probes

deduction Combined[W = std.semiring.Boolean] : Word -> Word [start=S, depth=12]
    extends Cases, O.Unbounded
    lexicon Probes

define recognized[n : Nat](words : String[Fin n]) : Bool !{} =
    let goals <- Combined.goals(words, Combined.weighted_nil)
    case goals
        Combined.weighted_cons(_, yes, _) =>
            return yes
        Combined.weighted_nil =>
            return false

test "S checks the inner activity and retains the outer activity" =
    expect recognized(n=3, words=["s", "right", "same"])
    expect not recognized(n=3, words=["s", "right", "active"])
    expect not recognized(n=3, words=["s", "left", "same"])
    expect not recognized(n=3, words=["off", "right", "same"])
```

Adding composition leaves the judgments unchanged. The inert outer slash on
`s` prevents it from serving as the primary functor in composition, though
its active inner slash allows substitution. The result of substitution
retains the inert outer slash that `same` requires.
