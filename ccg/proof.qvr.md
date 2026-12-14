# Checking a derivation

A chart tells us how many derivations a grammar licenses for a string and
what the best of them weighs. It does not tell us whether one particular
derivation, the one drawn in a paper or proposed by an annotator, is among
them. Given a derivation, which assignments of categories to the words
license it, and what interpretation does each assignment yield?

This module answers the question for an explicit *proof*, a tree that names
the rule used at each node and leaves the words implicit. Replaying a proof
against a sequence of lexical signs either derives a sign for the whole
sequence or locates the first step that fails. Changing the category
assigned to a single word can thus prevent a rule in the proof from
applying, and holding the assignment fixed while varying the grammar's
restrictions shows which restriction a derivation depends on. We describe
the proof terms, the conditions on a binary step, the replay of a proof
against its assignment, and the two ways of reading the result: `check`,
which returns the derived sign, and `inspect`, which returns the judgment at
every node.

## Proofs and judgments

A proof $\delta$ is built from five constructors:

$$\delta ::= \mathsf{Word} \mid \mathsf{Join}(\rho, \delta, \delta) \mid \mathsf{Raise}(d, p, T, \delta) \mid \mathsf{Conjoin}(\delta, \delta) \mid \mathsf{Change}(k, \delta).$$

A `Word` consumes the next lexical sign. A `Join` combines two subproofs by
the binary rule that its [history](normal_form.qvr.md#tracking-degree-and-origin)
$\rho$ names: composition $\mathbf{B}^n_d$, including application at
$n = 0$; substitution $\mathbf{S}_d$; the D combinator at degree $n \ge 1$;
or the attachment of a punctuation mark. A `Raise` raises its subproof over
the target $T$ in direction $d$ with mode $p$. A `Conjoin` coordinates two
subproofs around a coordinator, which it reads from the assignment between
them. A `Change` applies the $k$th of the grammar's unary conversions.

Replaying a proof against the signs $w_0 \ldots w_{n-1}$ establishes
judgments of the form

$$\delta \rhd [i, j) : X : m,$$

which state that $\delta$ consumes exactly the signs $w_i \ldots w_{j-1}$
and derives the category $X$ with the interpretation $m$. The base case is

$$\frac{w_i = X : m}{\mathsf{Word} \rhd [i, i+1) : X : m}$$

and a binary step has the form

$$\frac{\delta_1 \rhd [i, k) : X_1 : m_1 \qquad \delta_2 \rhd [k, j) : X_2 : m_2}{\mathsf{Join}(\rho, \delta_1, \delta_2) \rhd [i, j) : X : m}$$

subject to the conditions on $\rho$ given in the next section. A proof is
accepted if it derives a judgment over $[0, n)$, that is, if it consumes the
entire assignment.

A grammar supplies four things besides the proof: (i) a list of
conversions; (ii) a [`Spine`](rules.qvr.md#harmonic-and-crossed-steps),
which fixes how a composition is classified as harmonic or crossed; (iii) a
[normal-form policy](normal_form.qvr.md#local-restrictions); and (iv) a
*permission function*, which may reject any step on the basis of its rule
and the categories of its premises.

```qvr
# Each leaf consumes one lexical sign. The rule at each internal node
# determines how to combine the categories and interpretations of its
# children.
import grammar.sign as G
import grammar.derivation as V
import categorial as C
import ccg.rules as R
import ccg.semantics as S
import ccg.normal_form as N
import std.data as D
import std.syntax.lambda as L

export family Proof : Type
    constructor Word : Proof
    constructor Join : N.History * Proof * Proof -> Proof
    constructor Raise : C.Direction * C.Mode * C.Category * Proof -> Proof
    constructor Conjoin : Proof * Proof -> Proof
    constructor Change : Int * Proof -> Proof

#! A conversion specifies a source category, a target category, and an
#! operator on meanings. Its position in the grammar's list identifies it in
#! a proof.
export family Conversion : Type
    constructor Convert : C.Category * C.Category * L.Lambda.Term -> Conversion

family Item : Type
    constructor ItemAt : C.Category * L.Lambda.Term * N.History -> Item

#! A proof step and the sign derived at that step.
export family Judgment : Type
    constructor Judged : N.History * G.Sign[C.Category] -> Judgment

export family Problem : Type deriving (Eq, Show)
    constructor MissingWord : Int -> Problem
    constructor MissingCoordinator : Int -> Problem
    constructor MissingConversion : Int * Int -> Problem
    constructor RuleFailed : N.History * Int * Int -> Problem
    constructor UnusedWord : Int -> Problem

export family Inspection : Type
    constructor Accepted : G.Sign[C.Category] * V.Tree[Judgment] -> Inspection
    constructor Rejected : Problem -> Inspection

family Settings : Type
    constructor Config : D.List[Conversion] * R.Spine * N.Policy * (N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}) -> Settings

family Result[A : Type] : Type
    constructor Done : Item * A * D.List[G.Sign[C.Category]] * Int -> Result[A]
    constructor Fail : Problem -> Result[A]
```

## Licensing a binary step

A step $\mathsf{Join}(\rho, \delta_1, \delta_2)$ succeeds if four conditions
hold:

1. the permission function accepts $\rho$ for the categories of the two
   premises, returning the kinds of crossing it admits;
2. the normal-form policy [allows](normal_form.qvr.md#local-restrictions)
   $\rho$ given the histories of the two premises;
3. the [category operation](rules.qvr.md) for $\rho$ is defined on the two
   categories under the grammar's spine and the admitted crossing; and
4. the [operation on terms](semantics.qvr.md#applying-a-rule-directly-to-terms)
   for $\rho$ is defined at the degree that $\rho$ names.

The conclusion then pairs the category from (3) with the term from (4) and
records $\rho$ as its history.

In a backward combination, the primary functor occurs to the right of its
argument. To state restrictions on the primary functor independently of
where it occurs, we pass its category first to the permission function and
its history first to the policy. In the
[local grammar](examples/derivations.qvr.md#the-local-grammar), for
instance, the permission function allows backward crossed composition if
the targets of the two premises agree. The permission function can inspect
only the rule and the categories, while the policy can further distinguish
two premises of the same category by how they were derived.

With punctuation, the function receives the category of the expression to
which the mark attaches, followed by the category of the mark itself. The
direction specifies which side of the expression the mark occurs on, and the
conclusion keeps the category and the interpretation of the expression.

```qvr
# The direction of a binary rule tells us which premise to pass first.
define forwards(step : N.History) : D.Option[C.Direction] !{} =
    case step
        N.B(d, _) =>
            return D.Some(d)
        N.Substituted(d) =>
            return D.Some(d)
        N.Distributed(d, _) =>
            return D.Some(d)
        N.Punctuated(d) =>
            return D.Some(d)
        _ =>
            return D.None

define combine(spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, step : N.History, primary : Item, secondary : Item) : D.Option[Item] !{} =
    let ItemAt(a, f, h) = primary
    let ItemAt(b, g, k) = secondary
    let admitted <- permit(step, a, b)
    let ok <- N.allows(policy, step, h, k)
    case admitted
        D.Some(choice) if ok =>
            case step
                N.B(d, n) =>
                    let result <- R.compose(d, n, spine, choice, a, b)
                    case result
                        D.Some(x) =>
                            let meaning <- S.compose_term(n, f, g)
                            case meaning
                                D.Some(t) =>
                                    return D.Some(ItemAt(x, t, step))
                                D.None =>
                                    return D.None
                        D.None =>
                            return D.None
                N.Substituted(d) =>
                    let result <- R.substitute(d, choice, a, b)
                    case result
                        D.Some(x) =>
                            let meaning <- S.substitute_term(f, g)
                            return D.Some(ItemAt(x, meaning, step))
                        D.None =>
                            return D.None
                N.Distributed(d, n) =>
                    let result <- R.lifted(d, n, a, b)
                    case result
                        D.Some(x) =>
                            let meaning <- S.lifted_term(n, f, g)
                            case meaning
                                D.Some(t) =>
                                    return D.Some(ItemAt(x, t, step))
                                D.None =>
                                    return D.None
                        D.None =>
                            return D.None
                N.Punctuated(_) =>
                    return D.Some(ItemAt(a, f, step))
                _ =>
                    return D.None
        _ =>
            return D.None

define combine_in_order(spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, step : N.History, left : Item, right : Item) : D.Option[Item] !{} =
    let side <- forwards(step)
    case side
        D.Some(C.Right) =>
            combine(spine, policy, permit, step, left, right)
        D.Some(C.Left) =>
            combine(spine, policy, permit, step, right, left)
        D.None =>
            return D.None
```

## Consuming the lexical assignment

Checking a subtree returns its conclusion together with the part of the
assignment it did not consume and the position at which that part begins.
The three remaining constructors thread the assignment as follows.

For a conjunction, the remainder begins with the coordinator once we have
checked the left conjunct:

$$\frac{\delta_1 \rhd [i, k) : X_1 : f \qquad w_k = C : c \qquad \delta_2 \rhd [k+1, j) : X_2 : g}{\mathsf{Conjoin}(\delta_1, \delta_2) \rhd [i, j) : X_1 \sqcup X_2 : c\ f\ g}$$

The categories of the two conjuncts must unify, and the permission function
then decides whether a coordinator of category $C$ can conjoin expressions
of the resulting category. The coordinator applies to the meanings of the
conjuncts in left-to-right order.

For type raising, the policy and the permission function are consulted with
the history $\mathbf{T}_d$. The permission function receives the source
category and the raised category, so a grammar can fix the targets it admits
for each source:

$$\frac{\delta \rhd [i, j) : X : a}{\mathsf{Raise}({>}, p, T, \delta) \rhd [i, j) : T/_{p}(T\backslash_{p} X) : \lambda q.\ q\ a}$$

For a unary type change, we adopt a restricted version of the rule in
[Hockenmaier and Bisk (2010, p. 467)](https://aclanthology.org/C10-1053/).
The grammar lists a finite set of conversions, each of which specifies a
source category $Y$, a target category $Z$, and an operator $o$ on
meanings:

$$\frac{\delta \rhd [i, j) : X : m \qquad X \text{ and } Y \text{ unify}}{\mathsf{Change}(k, \delta) \rhd [i, j) : Z : o\ m}$$

A conversion cannot apply to the result of another conversion. Without this
condition, a pair of conversions between two categories would license proofs
of unbounded size over a single word.

```qvr
define replay[A : Type](settings : Settings, tip : Item * Int -> A !{}, branch : Item * D.List[A] -> A !{}, proof : Proof, words : D.List[G.Sign[C.Category]], start : Int) : Result[A] !{} =
    let Config(changes, spine, policy, permit) = settings
    case proof
        Word =>
            case words
                D.Cons(G.Paired(c, m), rest) =>
                    let item = ItemAt(c, m, N.Lexical)
                    let value <- tip(item, start)
                    return Done(item, value, rest, start + 1)
                D.Nil =>
                    return Fail(MissingWord(start))
        Join(step, left, right) =>
            let first <- replay[A](settings, tip, branch, left, words, start)
            case first
                Fail(problem) =>
                    return Fail(problem)
                Done(a, left_value, remaining, middle) =>
                    let second <- replay[A](settings, tip, branch, right, remaining, middle)
                    case second
                        Fail(problem) =>
                            return Fail(problem)
                        Done(b, right_value, rest, end) =>
                            let combined <- combine_in_order(spine, policy, permit, step, a, b)
                            case combined
                                D.Some(item) =>
                                    let value <- branch(item, D.Cons(left_value, D.Cons(right_value, D.Nil)))
                                    return Done(item, value, rest, end)
                                D.None =>
                                    return Fail(RuleFailed(step, start, end))
        Change(index, child) =>
            let conversion <- D.nth[Conversion](changes, index)
            case conversion
                D.Some(Convert(source, target, op)) =>
                    let premise <- replay[A](settings, tip, branch, child, words, start)
                    case premise
                        Done(ItemAt(c, m, h), child_value, rest, end) =>
                            let compatible <- C.matches(c, source)
                            let previous <- N.History.eq(h, N.Changed)
                            if compatible && not previous then
                                let item = ItemAt(target, L.App(op, m), N.Changed)
                                let value <- branch(item, D.Cons(child_value, D.Nil))
                                return Done(item, value, rest, end)
                            else
                                return Fail(RuleFailed(N.Changed, start, end))
                        Fail(problem) =>
                            return Fail(problem)
                D.None =>
                    return Fail(MissingConversion(index, start))
        Raise(d, mode, t, child) =>
            let premise <- replay[A](settings, tip, branch, child, words, start)
            case premise
                Done(ItemAt(x, m, h), child_value, rest, end) =>
                    let step = N.Raised(d)
                    let ok <- N.allows(policy, step, h, N.Lexical)
                    let raised <- R.raise_to(d, mode, x, t)
                    case raised
                        D.Some(out) if ok =>
                            let admitted <- permit(step, x, out)
                            case admitted
                                D.Some(_) =>
                                    let term <- S.raise_term(m)
                                    let item = ItemAt(out, term, step)
                                    let value <- branch(item, D.Cons(child_value, D.Nil))
                                    return Done(item, value, rest, end)
                                D.None =>
                                    return Fail(RuleFailed(step, start, end))
                        _ =>
                            return Fail(RuleFailed(step, start, end))
                Fail(problem) =>
                    return Fail(problem)
        Conjoin(left, right) =>
            let first <- replay[A](settings, tip, branch, left, words, start)
            case first
                Done(ItemAt(x, f, _), left_value, D.Cons(G.Paired(conj, op), remaining), middle) =>
                    let second <- replay[A](settings, tip, branch, right, remaining, middle + 1)
                    case second
                        Done(ItemAt(y, g, _), right_value, rest, end) =>
                            let agreement <- C.unify(x, y)
                            case agreement
                                D.Some(shared) =>
                                    let admitted <- permit(N.Coordinated, shared, conj)
                                    case admitted
                                        D.Some(_) =>
                                            let item = ItemAt(shared, L.App(L.App(op, f), g), N.Coordinated)
                                            let coordinator <- tip(ItemAt(conj, op, N.Lexical), middle)
                                            let value <- branch(item, D.Cons(left_value, D.Cons(coordinator, D.Cons(right_value, D.Nil))))
                                            return Done(item, value, rest, end)
                                        D.None =>
                                            return Fail(RuleFailed(N.Coordinated, start, end))
                                D.None =>
                                    return Fail(RuleFailed(N.Coordinated, start, end))
                        Fail(problem) =>
                            return Fail(problem)
                Done(_, _, D.Nil, middle) =>
                    return Fail(MissingCoordinator(middle))
                Fail(problem) =>
                    return Fail(problem)
```

## Reading the result

`check` returns the sign derived for the whole assignment, or `None` if any
step fails or any sign is left unread. A proof of a noun phrase can satisfy
the condition as well as a proof of a sentence can, so use
`grammar.sign.category` on the result to verify that the conclusion has a
particular category. To compare interpretations up to normalization, use
`grammar.sign.normal_meaning`, both from
[`grammar.sign`](https://github.com/quivers-dev/grammar/blob/main/grammar/sign.qvr.md).

If the grammar allows unary type changes, pass the list of conversions to
`check_with_changes`. Calling `check` amounts to taking this list to be
empty.

```qvr
define omit_tip(item : Item, position : Int) : Bool !{} =
    return false

define omit_branch(item : Item, children : D.List[Bool]) : Bool !{} =
    return false

#! Check the proof against the lexical signs in their order of occurrence.
#! The permission function can reject a step by returning None. Its two
#! arguments after the rule are the primary and secondary categories for a
#! binary combination, the source and result for raising, and the shared
#! category and the coordinator's category for conjunction.
export define check(spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : Proof, words : D.List[G.Sign[C.Category]]) : D.Option[G.Sign[C.Category]] !{} =
    check_with_changes(D.Nil, spine, policy, permit, proof, words)

#! Allow a single conversion from X : m to Y : op(m) at a time. Each
#! conversion must occur in the grammar's finite list.
export define check_with_changes(changes : D.List[Conversion], spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : Proof, words : D.List[G.Sign[C.Category]]) : D.Option[G.Sign[C.Category]] !{} =
    let result <- replay[Bool](Config(changes, spine, policy, permit), omit_tip, omit_branch, proof, words, 0)
    case result
        Done(ItemAt(c, m, _), _, D.Nil, _) =>
            return D.Some(G.Paired(c, m))
        _ =>
            return D.None
```

## Inspecting a proof

To see how a proof derives its conclusion, use `inspect` or pass a list of
conversions to `inspect_with_changes`. These operations use the same replay
as `check` and record the judgment at each node, that is, the rule and the
derived sign, in a tree of the type that
[`grammar.derivation`](https://github.com/quivers-dev/grammar/blob/main/grammar/derivation.qvr.md)
provides for every grammar formalism.

There are three aspects of this tree to note. First, the children of a node
are in surface order, so the primary functor of a backward rule follows its
argument. Second, a conjunction has three children, including a lexical leaf
for the coordinator. Finally, leaf positions count from zero in the supplied
assignment. When the assignment corresponds to part of a larger input, use
`grammar.derivation.map_locations` to change the alignment.

On failure, inspection reports the first problem encountered during replay.
Binary rules check the left premise before the right and check the inference
once both are available, so a failure inside a subproof is reported in
preference to a failure of the rule that contains it. A `RuleFailed` records
the rule and the half-open interval $[i, j)$ spanned by its premises. A
missing conversion is reported when its index is looked up, before its child
is checked. If the proof succeeds but leaves words unread, `UnusedWord`
gives the position of the first one. The
[inspection examples](examples/inspection.qvr.md) contrast these outcomes.

```qvr
define judgment(item : Item) : Judgment !{} =
    let ItemAt(c, m, step) = item
    return Judged(step, G.Paired(c, m))

define record_word(item : Item, position : Int) : V.Tree[Judgment] !{} =
    let label <- judgment(item)
    return V.Tip(label, V.AtToken(position))

define record_step(item : Item, children : D.List[V.Tree[Judgment]]) : V.Tree[Judgment] !{} =
    let label <- judgment(item)
    return V.DerivationBranch(label, children)

export define inspect_with_changes(changes : D.List[Conversion], spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : Proof, words : D.List[G.Sign[C.Category]]) : Inspection !{} =
    let result <- replay[V.Tree[Judgment]](Config(changes, spine, policy, permit), record_word, record_step, proof, words, 0)
    case result
        Done(ItemAt(c, m, _), tree, D.Nil, _) =>
            return Accepted(G.Paired(c, m), tree)
        Done(_, _, D.Cons(_, _), end) =>
            return Rejected(UnusedWord(end))
        Fail(problem) =>
            return Rejected(problem)

export define inspect(spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : Proof, words : D.List[G.Sign[C.Category]]) : Inspection !{} =
    inspect_with_changes(D.Nil, spine, policy, permit, proof, words)
```

The [derivation tests](examples/derivations.qvr.md) hold a lexical
assignment fixed and vary the rules, the policy, and the permission
function. To relate the words of an accepted proof by the argument positions
they fill, or to test whether two proofs differ only in bracketing, see the
[dependency analysis](dependencies.qvr.md).

## References

- Hockenmaier, J., & Bisk, Y. (2010). Normal-form parsing for combinatory categorial grammars with generalized composition and type-raising. *Proceedings of the 23rd International Conference on Computational Linguistics (Coling 2010)*, 465–473. [aclanthology.org/C10-1053](https://aclanthology.org/C10-1053/)
