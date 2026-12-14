# Predicate-argument dependencies

Which word fills which argument position of which other word in a derivation?
In a grammar restricted to application, the answer can be read directly off
the tree, since each functor combines with the constituent that fills its
outermost argument position. Composition and type raising break this
correspondence. In *Jo likes and Mo hates beans*, for instance, *beans* never
combines with either verb, though it fills the object position of both. The
[proof inspector](proof.qvr.md#inspecting-a-proof) reports the sign derived
at each step of such a derivation, but it leaves the relation between the
words implicit in the interpretation.

This module makes that relation explicit. Following the practice of reading
word-word dependencies off the predicate-argument structure that a CCG
derivation builds ([Clark, Hockenmaier, & Steedman, 2002](https://doi.org/10.3115/1073083.1073138);
[Hockenmaier & Steedman, 2007](https://doi.org/10.1162/coli.2007.33.3.355)),
we (i) replay a proof with a distinct variable standing for the meaning of
each word, (ii) normalize the resulting term, and (iii) list every triple of
a functor, one of its argument positions, and the word heading the argument
that fills it. Two derivations with the same normal term are instances of
what is often termed *spurious ambiguity*
([Eisner, 1996](https://doi.org/10.3115/981863.981874)), and so the same
term also gives a test for whether two proofs differ in more than their
bracketing.

## The skeleton of a derivation

Let $w_0 \ldots w_{n-1}$ be the lexical signs that a proof $\delta$ consumes.
Under the [Curry-Howard reading](https://en.wikipedia.org/wiki/Curry%E2%80%93Howard_correspondence)
of the combinatory rules, the interpretation that the
[proof checker](proof.qvr.md) assigns to $\delta$ is a lambda term built
from the lexical meanings by the [terms for the rules](semantics.qvr.md#the-combinators-as-lambda-terms).
We refer to the term $\sigma(\delta)$ obtained by supplying the free variable
$x_i$ in place of the meaning of $w_i$ as the *skeleton* of $\delta$. Since
the checker consults only the categories when it decides whether a rule
applies, $\delta$ is accepted with the variables exactly when it is accepted
with the original meanings.

The skeleton abstracts from what the words mean and retains how the
derivation relates them. Its
[β-normal form](https://en.wikipedia.org/wiki/Beta_normal_form) has the
shape

$$\lambda y_1 \ldots y_m.\ h\ t_0 \cdots t_{k-1},$$

where the head $h$ is either one of the $x_i$, one of the bound variables
$y_j$, or a constant, and each $t_j$ has the same shape in turn. We write a
dependency as a triple $\langle i, k, d \rangle$, which states that the
word at position $d$ heads the argument filling position $k$ of the word at
position $i$. Word positions count from zero in the assignment, as they do
in the inspector's tree, and argument positions count from zero beginning
with the outermost slash of the functor's category, which is the first
argument that the functor's meaning receives.

```qvr
import grammar.sign as G
import grammar.derivation as V
import categorial as C
import ccg.rules as R
import ccg.normal_form as N
import ccg.proof as P
import std.data as D
import std.syntax.lambda as L

#! Depends(i, k, d) states that the word at position d heads the argument
#! filling position k of the word at position i. Both kinds of position
#! count from zero, and position zero of a functor corresponds to its
#! outermost slash.
export family Dependency : Type deriving (Eq, Ord, Show)
    constructor Depends : Int * Int * Int -> Dependency

#! A resolved analysis pairs the derived category with the normal form of
#! the skeleton and lists the dependencies in increasing order without
#! repetition. An unresolved analysis reports the problem that the proof
#! inspector found.
export family Analysis : Type
    constructor Resolved : G.Sign[C.Category] * D.List[Dependency] -> Analysis
    constructor Unresolved : P.Problem -> Analysis

# The variable with de Bruijn index i outside every binder stands for the
# meaning of the word at position i.
define anchor(words : D.List[G.Sign[C.Category]], position : Int) : D.List[G.Sign[C.Category]] !{} =
    case words
        D.Nil =>
            return D.Nil
        D.Cons(G.Paired(c, _), rest) =>
            let tail <- anchor(rest, position + 1)
            return D.Cons(G.Paired(c, L.Lambda.Term.var(position)), tail)
```

## Coordination

The checker interprets a coordination of two constituents with meanings $f$
and $g$ as the coordinator applied to $f$ and then to $g$. If the coordinator
were a bare variable $x_c$, the skeleton of *Jo likes and Mo hates beans*
would apply $x_c\ f\ g$ to $x_{\textit{beans}}$, and the object would be
recorded as a third argument of *and* without being related to either verb.

We thus give the coordinator the pointwise interpretation of
[Partee and Rooth (1983)](https://doi.org/10.1515/9783110852820.361). For
conjuncts whose category takes $n$ arguments, the coordinator at position
$c$ contributes

$$\Phi_n(x_c) = \lambda f\, g\, z_1 \ldots z_n.\ x_c\ (f\ z_1 \cdots z_n)\ (g\ z_1 \cdots z_n),$$

so that each argument of the coordinate structure is passed to both
conjuncts. At $n = 0$ this is $x_c$ itself up to
[η-conversion](https://en.wikipedia.org/wiki/Lambda_calculus#%CE%B7-reduction).
The number $n$ is the [arity](rules.qvr.md#targets-and-arities) of the
category that the two conjuncts share, which the inspector's tree records at
the node for the coordination along with the position of the coordinator.

```qvr example
let c = L.Lambda.Term.var(0)
let f = L.Lambda.Term.var(2)
let g = L.Lambda.Term.var(1)
let z = L.Lambda.Term.var(0)
expect pointwise(1, c) == D.Some(L.Lam(L.Lam(L.Lam(L.App(L.App(L.Lambda.Term.var(3), L.App(f, z)), L.App(g, z))))))
expect pointwise(0, c) == D.Some(L.Lam(L.Lam(L.App(L.App(L.Lambda.Term.var(2), g), z))))
expect pointwise(-1, c) == D.None
```

```qvr
define saturate(k : Int, remaining : Int, term : L.Lambda.Term) : L.Lambda.Term !{} =
    if k == 0 then
        return term
    else
        saturate(k - 1, remaining - 1, L.App(term, L.Lambda.Term.var(remaining - 1)))

define abstract(k : Int, term : L.Lambda.Term) : L.Lambda.Term !{} =
    if k == 0 then
        return term
    else
        abstract(k - 1, L.Lam(term))

# For n >= 0, build Φ_n(c). Shifting c keeps its free variables free beneath
# the n + 2 binders.
define conjunction(n : Int, c : L.Lambda.Term) : L.Lambda.Term !{} =
    let operator <- L.Lambda.Term.shift(c, 0, n + 2)
    let left <- saturate(n, n, L.Lambda.Term.var(n + 1))
    let right <- saturate(n, n, L.Lambda.Term.var(n))
    abstract(n + 2, L.App(L.App(operator, left), right))

#! Interpret a coordinator c pointwise over conjuncts that take n arguments,
#! giving λf g z1 … zn. c (f z1 … zn) (g z1 … zn). A negative n yields None.
export define pointwise(n : Int, c : L.Lambda.Term) : D.Option[L.Lambda.Term] !{} =
    if n < 0 then
        return D.None
    else
        let term <- conjunction(n, c)
        return D.Some(term)

# Each coordination in the inspected tree has three children, the second of
# which is the leaf for the coordinator. Pair the coordinator's position with
# its pointwise interpretation at the arity of the conjoined category.
define coordinators(tree : V.Tree[P.Judgment]) : D.List[Int * L.Lambda.Term] !{} =
    case tree
        V.Tip(_, _) =>
            return D.Nil
        V.DerivationBranch(P.Judged(step, G.Paired(c, _)), children) =>
            let nested <- among(children)
            case (step, children)
                (N.Coordinated, D.Cons(_, D.Cons(V.Tip(_, V.AtToken(p)), _))) =>
                    let n <- R.arity(c)
                    let term <- conjunction(n, L.Lambda.Term.var(p))
                    return D.Cons((p, term), nested)
                _ =>
                    return nested

define among(children : D.List[V.Tree[P.Judgment]]) : D.List[Int * L.Lambda.Term] !{} =
    case children
        D.Nil =>
            return D.Nil
        D.Cons(child, rest) =>
            let first <- coordinators(child)
            let others <- among(rest)
            D.append[Int * L.Lambda.Term](first, others)

define distribute(words : D.List[G.Sign[C.Category]], sites : D.List[Int * L.Lambda.Term], position : Int) : D.List[G.Sign[C.Category]] !{} =
    case words
        D.Nil =>
            return D.Nil
        D.Cons(G.Paired(c, m), rest) =>
            let tail <- distribute(rest, sites, position + 1)
            let site <- D.lookup[Int, L.Lambda.Term](D.eq_int, position, sites)
            let meaning <- D.option_get_or[L.Lambda.Term](site, m)
            return D.Cons(G.Paired(c, meaning), tail)
```

## Reading the dependencies off a normal form

Consider a subterm $h\ t_0 \cdots t_{k-1}$ of the normal skeleton that is not
itself the function part of a larger application. If $h$ is the variable
$x_i$, the word at position $i$ has received $k$ arguments, and each $t_j$
contributes the dependencies $\langle i, j, d \rangle$ for $d$ among the
*lexical heads* of $t_j$. We define the lexical heads of a term by recursion
on its shape:

$$\mathrm{hd}(\lambda y.\ t) = \mathrm{hd}(t), \qquad \mathrm{hd}(x_i\ t_0 \cdots t_{k-1}) = \lbrace i \rbrace, \qquad \mathrm{hd}(y\ t_0 \cdots t_{k-1}) = \emptyset,$$

$$\mathrm{hd}(c\ t_0 \cdots t_{k-1}) = \mathrm{hd}(t_0) \cup \cdots \cup \mathrm{hd}(t_{k-1}),$$

where $y$ is a bound variable and $c$ is a constant. The first clause says
that an argument which still lacks arguments of its own is headed by the
same word as its body. The third says that an argument headed by a bound
variable has no lexical head: the position it would fill is still open in
the derived category, or it has been passed to a functor that does not
relate it to a word. The last clause concerns the constants that a
[type change](proof.qvr.md#consuming-the-lexical-assignment) introduces.
Since such a constant is not a word, it is transparent, and the term it
applies to keeps its heads. The pairs, projections, and monadic operators of
the [lambda calculus](https://quivers.dev/reference/qvr/object-languages/)
that a type change may also introduce are transparent in the same way.

The set of dependencies of the skeleton collects the contributions of all
such subterms, including those inside the arguments $t_j$ and beneath
binders. A word that fills two positions, as the shared argument of
[substitution](semantics.qvr.md#sharing-and-embedding) does, thus
contributes one dependency for each. And an argument that β-reduction
copies contributes its internal dependencies once, because we return a set.

```qvr example
let likes = L.Lambda.Term.var(1)
let jo = L.Lambda.Term.var(2)
let open = L.Lam(L.App(L.App(likes, L.Lambda.Term.var(0)), jo))
expect dependencies(open) == D.Cons(Depends(0, 1, 1), D.Nil)
expect dependencies(L.App(open, L.Lambda.Term.var(2))) == D.Cons(Depends(0, 0, 2), D.Cons(Depends(0, 1, 1), D.Nil))
```

In the example, the term `open` is $\lambda z.\ x_0\ z\ x_1$, that is, the
skeleton of *Jo likes* with *likes* at position zero and *Jo* at position
one. Beneath the binder, the indices of both free variables are one greater
than the positions they stand for. Only the subject position is filled. Applying
the term to $x_2$ fills the object position as well.

```qvr
# Peel the arguments off an application, recording the binding depth at
# which each occurs.
define unwind(t : L.Lambda.Term, arguments : D.List[L.Lambda.Term * Int], depth : Int) : L.Lambda.Term * D.List[L.Lambda.Term * Int] !{} =
    case t motive => L.Lambda.Term * D.List[L.Lambda.Term * Int]
        L.App(f, a) =>
            unwind(f, D.Cons((a, depth), arguments), depth)
        _ =>
            return (t, arguments)

# The immediate subterms of a head that is neither a variable nor a constant,
# each with the depth at which it occurs.
define parts(h : L.Lambda.Term, depth : Int) : D.List[L.Lambda.Term * Int] !{} =
    case h motive => D.List[L.Lambda.Term * Int]
        L.Lam(body) =>
            return D.Cons((body, depth + 1), D.Nil)
        L.Pair(a, b) =>
            return D.Cons((a, depth), D.Cons((b, depth), D.Nil))
        L.Fst(a) =>
            return D.Cons((a, depth), D.Nil)
        L.Snd(a) =>
            return D.Cons((a, depth), D.Nil)
        L.Return(a) =>
            return D.Cons((a, depth), D.Nil)
        L.Bind(m, body) =>
            return D.Cons((m, depth), D.Cons((body, depth + 1), D.Nil))
        _ =>
            return D.Nil

# A variable whose index reaches past the enclosing binders is free, and its
# index less the depth is a word position.
define word_of(h : L.Lambda.Term, depth : Int) : D.Option[Int] !{} =
    case h motive => D.Option[Int]
        L.Lambda.Term.var(i) =>
            if i >= depth then
                return D.Some(i - depth)
            else
                return D.None
        _ =>
            return D.None

define variable(h : L.Lambda.Term) : Bool !{} =
    case h motive => Bool
        L.Lambda.Term.var(_) =>
            return true
        _ =>
            return false

define heads(t : L.Lambda.Term, depth : Int) : D.List[Int] !{} =
    let spine <- unwind(t, D.Nil, depth)
    let atomic <- variable(spine[0])
    if atomic then
        let word <- word_of(spine[0], depth)
        D.option_to_list[Int](word)
    else
        let inner <- parts(spine[0], depth)
        let operands <- D.append[L.Lambda.Term * Int](inner, spine[1])
        heads_among(operands)

define heads_among(operands : D.List[L.Lambda.Term * Int]) : D.List[Int] !{} =
    case operands
        D.Nil =>
            return D.Nil
        D.Cons(operand, rest) =>
            let first <- heads(operand[0], operand[1])
            let others <- heads_among(rest)
            D.append[Int](first, others)

define fill(head : Int, slot : Int, fillers : D.List[Int], tail : D.List[Dependency]) : D.List[Dependency] !{} =
    case fillers
        D.Nil =>
            return tail
        D.Cons(d, rest) =>
            let others <- fill(head, slot, rest, tail)
            return D.Cons(Depends(head, slot, d), others)

define slots(head : Int, slot : Int, arguments : D.List[L.Lambda.Term * Int]) : D.List[Dependency] !{} =
    case arguments
        D.Nil =>
            return D.Nil
        D.Cons(argument, rest) =>
            let fillers <- heads(argument[0], argument[1])
            let others <- slots(head, slot + 1, rest)
            fill(head, slot, fillers, others)

define collect(t : L.Lambda.Term, depth : Int) : D.List[Dependency] !{} =
    let spine <- unwind(t, D.Nil, depth)
    let word <- word_of(spine[0], depth)
    let inner <- parts(spine[0], depth)
    let operands <- D.append[L.Lambda.Term * Int](inner, spine[1])
    let nested <- collect_among(operands)
    case word
        D.Some(h) =>
            let own <- slots(h, 0, spine[1])
            D.append[Dependency](own, nested)
        D.None =>
            return nested

define collect_among(operands : D.List[L.Lambda.Term * Int]) : D.List[Dependency] !{} =
    case operands
        D.Nil =>
            return D.Nil
        D.Cons(operand, rest) =>
            let first <- collect(operand[0], operand[1])
            let others <- collect_among(rest)
            D.append[Dependency](first, others)

define distinct(sorted : D.List[Dependency]) : D.List[Dependency] !{} =
    case sorted
        D.Cons(a, D.Cons(b, rest)) =>
            let same <- Dependency.eq(a, b)
            let tail <- distinct(D.Cons(b, rest))
            if same then
                return tail
            else
                return D.Cons(a, tail)
        _ =>
            return sorted

#! Normalize a term whose free variable i stands for the word at position i
#! and list its dependencies in increasing order of functor, argument
#! position, and dependent, without repetition.
export define dependencies(skeleton : L.Lambda.Term) : D.List[Dependency] !{} =
    let normal <- L.Lambda.Term.normalize(skeleton)
    let found <- collect(normal, 0)
    let sorted <- D.sort[Dependency](Dependency.ord, found)
    distinct(sorted)
```

## Analyzing a proof

To analyze a proof, we inspect it twice. The first inspection uses the bare
variables and locates each coordinator together with the category it
conjoins. The second replaces the meaning of each coordinator with
$\Phi_n(x_c)$ and yields the skeleton. Since neither replacement changes a
category, the two inspections accept or reject the proof together, and a
rejection reports the same [problem](proof.qvr.md#inspecting-a-proof) that
the inspector reports for the original assignment.

`analyze` takes the arguments of [`check`](proof.qvr.md#reading-the-result),
and `analyze_with_changes` additionally takes the grammar's list of
conversions. The meanings in the assignment are ignored, so the same call
serves a grammar whose lexical meanings are placeholders.

```qvr
#! Replay the proof over the categories of the assignment and report the
#! derived category, the normal skeleton, and the dependencies. The
#! permission function has the interpretation it has for `ccg.proof.check`.
export define analyze_with_changes(changes : D.List[P.Conversion], spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : P.Proof, words : D.List[G.Sign[C.Category]]) : Analysis !{} =
    let anchored <- anchor(words, 0)
    let first <- P.inspect_with_changes(changes, spine, policy, permit, proof, anchored)
    case first
        P.Rejected(problem) =>
            return Unresolved(problem)
        P.Accepted(_, tree) =>
            let sites <- coordinators(tree)
            let lifted <- distribute(anchored, sites, 0)
            let second <- P.inspect_with_changes(changes, spine, policy, permit, proof, lifted)
            case second
                P.Rejected(problem) =>
                    return Unresolved(problem)
                P.Accepted(G.Paired(c, m), _) =>
                    let normal <- L.Lambda.Term.normalize(m)
                    let found <- dependencies(normal)
                    return Resolved(G.Paired(c, normal), found)

#! Analyze a proof in a grammar without unary type changes.
export define analyze(spine : R.Spine, policy : N.Policy, permit : N.History * C.Category * C.Category -> D.Option[R.Crossing] !{}, proof : P.Proof, words : D.List[G.Sign[C.Category]]) : Analysis !{} =
    analyze_with_changes(D.Nil, spine, policy, permit, proof, words)
```

## Equivalent derivations

We say that two proofs over the same assignment are *equivalent* if they
derive the same category and their skeletons have the same β-normal form.
Since β-equality is preserved by substitution, equivalent proofs receive
β-equal interpretations under every choice of lexical meanings, provided
that coordinators are interpreted pointwise. Equivalent proofs thus have the
same dependencies. The converse can fail, since two skeletons that apply a
bound variable to the same words in different orders are distinct terms that
relate no word to another.

This is the relation that a [normal form](normal_form.qvr.md) is meant to
cut down. The [`Eisner`](normal_form.qvr.md#policies-on-rule-histories)
policy, for instance, rejects the derivation of *Jo likes Mo* that raises
the subject and composes it with the verb, and it accepts the equivalent
derivation by two applications. The [dependency
examples](examples/dependencies.qvr.md#one-reading-two-derivations) check
both facts against the same assignment.

```qvr
#! Two resolved analyses are equivalent when their categories are equal and
#! their normal skeletons are equal up to the names of bound variables. An
#! unresolved analysis is equivalent to nothing.
export define equivalent(first : Analysis, second : Analysis) : Bool !{} =
    case (first, second)
        (Resolved(G.Paired(c, m), _), Resolved(G.Paired(d, n), _)) =>
            let same_category <- C.Category.eq(c, d)
            let same_skeleton <- L.Lambda.Term.eq(m, n)
            return same_category && same_skeleton
        _ =>
            return false
```

## What the dependencies do not record

A potential worry about this definition is that it identifies the head of an
argument with the functor of its outermost application, so that a modified
noun is headed by its modifier and a clause containing an adverb by the
adverb. While a head-driven convention would instead pass the head of a
modifier's argument through the modifier, as the lexical annotations of
[CCGbank](https://doi.org/10.1162/coli.2007.33.3.355) do, such a convention
requires information about each lexical entry that a category does not
supply. The functor convention needs only the derivation. It does mean that
the dependent in a triple should be read as the functor of the argument, and
not as its head in the sense of
[X-bar theory](https://en.wikipedia.org/wiki/X-bar_theory).

There are two further limits to note. First, the skeleton reflects the
categories as the lexicon assigns them. A quantifier with the lexical
category $S/(S\backslash NP)$ takes the verb phrase as its argument, and so
the dependency runs from the quantifier to the verb, while a noun phrase
that the grammar raises to the same category is recorded as an argument of
the verb. Second, a dependency that a word mediates through its own meaning
is not recovered. A relative pronoun of category
$(N\backslash N)/(S/NP)$ applies to a clause whose object position is
bound by an abstraction, and nothing in the derivation identifies that
position with the noun the relative clause modifies. Recovering such a
dependency would require a skeleton that expands selected lexical meanings
instead of replacing them, which remains a live possibility for extending
the analysis.

Finally, the test for equivalence compares β-normal forms and does not
η-reduce them. Two proofs of a functional category whose skeletons differ
only by η-conversion are thus reported as inequivalent, so `equivalent` is
sound as a test for spurious ambiguity and may be incomplete.

The [dependency examples](examples/dependencies.qvr.md) work through
right-node raising, coordination of transitive verbs, a shared object under
substitution, an attachment ambiguity, and a type change. For the
intermediate signs of the same proofs, see the
[inspection examples](examples/inspection.qvr.md).

## References

- Clark, S., Hockenmaier, J., & Steedman, M. (2002). Building deep dependency structures with a wide-coverage CCG parser. *Proceedings of the 40th Annual Meeting of the Association for Computational Linguistics*, 327–334. [doi:10.3115/1073083.1073138](https://doi.org/10.3115/1073083.1073138)
- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Hockenmaier, J., & Steedman, M. (2007). CCGbank: A corpus of CCG derivations and dependency structures extracted from the Penn Treebank. *Computational Linguistics*, 33(3), 355–396. [doi:10.1162/coli.2007.33.3.355](https://doi.org/10.1162/coli.2007.33.3.355)
- Partee, B., & Rooth, M. (1983). Generalized conjunction and type ambiguity. In R. Bäuerle, C. Schwarze, & A. von Stechow (Eds.), *Meaning, use, and interpretation of language* (pp. 361–383). De Gruyter. [doi:10.1515/9783110852820.361](https://doi.org/10.1515/9783110852820.361)
