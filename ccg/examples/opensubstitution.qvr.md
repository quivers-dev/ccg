# Substitution with directional slashes

In [OpenCCG substitution](../openccg.qvr.md#substitution-in-the-openccg-implementation),
the rule checks the activity of the primary's inner slash and the modes of
the two slashes that take the shared argument. It does not check the
activity of those two slashes. The primary functor can thus have an inert
outer slash, as `s` does. The inner slash of `s` is active, and the two
slashes taking the shared argument admit crossed combination, so `s` and
`right` combine by forward crossed substitution into $A\backslash U$.

Each of the other probes changes one property. Replacing `s` with `off`
makes the inner slash inert. Changing the secondary functor from `right` to
`left` changes its mode to `CrossLeft`, allowing us to test the asymmetry in
OpenCCG's mode matcher while holding the activity of the slashes fixed.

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

The grammar `Share` derives *s right same* once and rejects the other three
strings, as the [independent proof counts](../../checks/test_ccg_formalisms.py)
confirm. To determine whether composition admits any of those strings, we
use the same lexicon in the Boolean
[semiring](https://quivers.dev/reference/qvr/semirings/)
$(\lbrace \bot, \top \rbrace, \lor, \land, \bot, \top)$, which records
whether a proof exists regardless of how many proofs we can derive.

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

For the conditions under which composition itself makes a slash inert, see
the [directional examples](directional.qvr.md).
