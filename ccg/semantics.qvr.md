# Meanings for a categorial grammar

What does a derivation mean? In a categorial grammar the answer is fixed by
the derivation itself. Each category corresponds to a semantic type, each
combinatory rule to an operation on meanings of those types, and the meaning
of a constituent is obtained by applying the operation for the rule that
derived it to the meanings of its parts
([Steedman, 2000](https://doi.org/10.7551/mitpress/6591.001.0001)). A
constituent of category $S/NP$, for instance, combines with an $NP$ to its
right to form a sentence, and its interpretation applies to the
interpretation of the noun phrase.

This module provides that correspondence in two forms. The first is a set of
chart signatures whose items pair a category with a meaning, so that a parse
builds both at once. The second is a set of operations that apply the
interpretation of a rule directly to
[lambda terms](https://quivers.dev/reference/qvr/object-languages/), which
the [proof checker](proof.qvr.md) and
[Multiset-CCG](multiset.qvr.md) use when they replay one derivation. We
begin with the terms for the combinators, turn to the chart signatures and
the quotation of their items as signs, and end with the operations on terms.

## The combinators as lambda terms

Let $\tau$ map each atomic category to a base type and each functor to a
function type, ignoring the direction of the slash:

$$\tau(X/Y) = \tau(X\backslash Y) = \tau(Y) \to \tau(X).$$

Under the
[Curry-Howard correspondence](https://en.wikipedia.org/wiki/Curry%E2%80%93Howard_correspondence),
a derivation of category $X$ is then a term of type $\tau(X)$ in the
[simply typed lambda calculus](https://en.wikipedia.org/wiki/Simply_typed_lambda_calculus),
and each rule contributes a closed term, its *combinator*. Writing $f$ for
the meaning of the primary premise and $g$ for that of the secondary, the
rules of the [chart](../ccg.qvr.md#categories-and-rules) have the following
interpretations.

| Rule | Premises | Conclusion |
| --- | --- | --- |
| Application | $X/Y : f \quad Y : a$ | $X : f\ a$ |
| Composition | $X/Y : f \quad Y/Z : g$ | $X/Z : \lambda z.\ f\ (g\ z)$ |
| Type raising | $X : a$ | $T/(T\backslash X) : \lambda p.\ p\ a$ |
| Substitution | $(X/Y)/Z : f \quad Y/Z : g$ | $X/Z : \lambda z.\ f\ z\ (g\ z)$ |
| D | $X/(Y/Z) : f \quad Y/W : g$ | $X/(W/Z) : \lambda h.\ f\ (\lambda z.\ g\ (h\ z))$ |

Composition, type raising, and substitution are the combinators that the
CCG literature, following
[combinatory logic](https://en.wikipedia.org/wiki/Combinatory_logic), writes
as $\mathbf{B} = \lambda f g z.\ f\ (g\ z)$,
$\mathbf{T} = \lambda a p.\ p\ a$, and
$\mathbf{S} = \lambda f g z.\ f\ z\ (g\ z)$. The interpretation of a rule
does not depend on the directions of its slashes, so the backward and
crossed variants of each rule share the term given for the forward harmonic
one. At degree $n$, composition abstracts over all the arguments that the
secondary functor still lacks:

$$\mathbf{B}^n = \lambda f\, g\, z_n \ldots z_1.\ f\ (g\ z_n \cdots z_1),$$

where $z_n$ is the argument of the outermost transferred slash and thus the
first that the result receives
([Eisner, 1996, §2, (4)](https://doi.org/10.3115/981863.981874)).

## Signs

A chart that builds meanings alongside categories needs a single type for
what it derives. `Sign` serves this purpose. Its values represent a
category, a meaning, or an item pairing the two, and
[deriving `Quote`](https://quivers.dev/reference/qvr/meta-and-deriving/)
for a signature lets a program read a chart item back as a `Sign`. The two
quotations below cover, respectively, items whose meanings combine by
application alone and items whose meanings also contain abstractions.

```qvr
import grammar as Base
import std.data as D
import std.syntax.lambda as L
import categorial as C
import grammar.sign as G

#! A sign represents a category, a meaning, or a chart item pairing a
#! category with its meaning.
#! example "an item":
#!     expect sign_category(s=Spanned(Over(Atom("S"), Atom("NP")), Atom("sees"))) == D.Some(C.Over(C.Atom("S"), C.Atom("NP")))
export family Sign : Type deriving (Eq, Show)
    constructor Atom : String -> Sign
    constructor Over : Sign * Sign -> Sign
    constructor Under : Sign * Sign -> Sign
    constructor Spanned : Sign * Sign -> Sign
    constructor Apply : Sign * Sign -> Sign
    constructor Abstract : Sign * Sign -> Sign
    constructor Variable : Sign -> Sign
    constructor Bound : Int -> Sign

export meta define atom(constructor : String, label : String) : MorphClause !{} =
    Base.quote_atom("Atom", constructor, label)

export meta define atoms(owner : String, labels : Seq[String]) : Seq[MorphClause] !{} =
    Base.quote_atoms("Atom", owner, labels)

#! Quote the categories and applications that make up a chart item.
meta define semantic_quote : Morph !{} =
    let s <- atom("Semantic.S", "S")
    let fwd = MorphClause("Semantic.Fwd", ValueCall("Over", SeqCons(ValueVar("arg0"), SeqCons(ValueVar("arg1"), SeqNil))))
    let bwd = MorphClause("Semantic.Bwd", ValueCall("Under", SeqCons(ValueVar("arg0"), SeqCons(ValueVar("arg1"), SeqNil))))
    let span = MorphClause("Semantic.span", ValueCall("Spanned", SeqCons(ValueVar("arg2"), SeqCons(ValueVar("arg3"), SeqNil))))
    let app = MorphClause("Semantic.App", ValueCall("Apply", SeqCons(ValueVar("arg0"), SeqCons(ValueVar("arg1"), SeqNil))))
    return Morph(SeqCons(s, SeqCons(fwd, SeqCons(bwd, SeqCons(span, SeqCons(app, SeqNil))))))

#! Extend the quotation to lambda abstractions and the variables they bind.
meta define binding_quote : Morph !{} =
    let core <- semantic_quote()
    case core
        Morph(clauses) =>
            let lam = MorphClause("G.Binding.Lam", ValueCall("Abstract", SeqCons(ValueVar("arg0"), SeqCons(ValueVar("arg1"), SeqNil))))
            let bound = MorphClause("G.Binding.bound", ValueCall("Bound", SeqCons(ValueVar("arg0"), SeqNil)))
            return Morph(SeqCons(lam, SeqCons(bound, clauses)))
```

## Extending the chart

A chart item has the form `span(I, J, X, M)`, where `M` is the meaning of
the constituent of category `X`. Whether the functor precedes or follows its
argument, the interpretation of application is `App(F, A)`, where `F` is the
interpretation of the functor.

If a lexical entry or a combinator introduces a lambda abstraction, the
grammar also needs `Binding`, which
[`grammar.sign`](https://github.com/quivers-dev/grammar/blob/main/grammar/sign.qvr.md)
provides for abstraction in a deduction. In composition, for instance, the
result binds one variable for each argument transferred from the secondary
functor, as $\mathbf{B}^n$ requires. The signatures instantiate degrees one
through three, with all transferred slashes pointing the same way.

```qvr
#! The signature includes the sentence category, the two slashes, and chart
#! items whose meanings can combine by application.
export deduction signature Semantic
    atoms S, Fwd, Bwd, span, App

#! A grammar extending Binding can abstract over a variable in the
#! interpretation of a constituent.
export deduction signature Binding
    extends Semantic, G.Binding

#! Quote items whose meanings combine by application as `Sign` values. Each
#! atom introduced in the extending deduction needs a corresponding clause.
export deduction signature Reified deriving (Quote[Sign via semantic_quote])
    extends Semantic

#! Quote a chart item as a `Sign`, retaining abstractions and the variables
#! they bind.
export deduction signature ReifiedBinding deriving (Quote[Sign via binding_quote])
    extends Binding

#! In either direction of application, apply the interpretation of the
#! functor to that of its argument.
export deduction signature Application
    extends Semantic
    rule forward_application : span(I, K, Fwd(X, Y), F), span(K, J, Y, A) |- span(I, J, X, App(F, A))
    rule backward_application : span(I, K, Y, A), span(K, J, Bwd(X, Y), F) |- span(I, J, X, App(F, A))

#! In harmonic composition of degrees one through three, abstract over the
#! arguments that the secondary functor still requires.
export deduction signature HarmonicComposition
    extends Application, Binding
    rule forward_harmonic[n : Nat, e : C.Dir] : span(I, K, Fwd(X, Y), F), span(K, J, Y |e Z ... n, G) |- span(I, J, X |e Z ... n, Lam(z ... n, App(F, G |App z ... n)))
    rule backward_harmonic[n : Nat, e : C.Dir] : span(I, K, Y |e Z ... n, G), span(K, J, Bwd(X, Y), F) |- span(I, J, X |e Z ... n, Lam(z ... n, App(F, G |App z ... n)))
    rules forward_harmonic[n <= 3, e in {Fwd}] where n > 0, backward_harmonic[n <= 3, e in {Bwd}] where n > 0

#! Crossed composition reverses the direction of the transferred slashes
#! relative to the primary slash. For degrees one through three, the
#! interpretation abstracts over the transferred arguments as in harmonic
#! composition.
export deduction signature CrossedComposition
    extends Application, Binding
    rule forward_crossed[n : Nat, e : C.Dir] : span(I, K, Fwd(X, Y), F), span(K, J, Y |e Z ... n, G) |- span(I, J, X |e Z ... n, Lam(z ... n, App(F, G |App z ... n)))
    rule backward_crossed[n : Nat, e : C.Dir] : span(I, K, Y |e Z ... n, G), span(K, J, Bwd(X, Y), F) |- span(I, J, X |e Z ... n, Lam(z ... n, App(F, G |App z ... n)))
    rules forward_crossed[n <= 3, e in {Bwd}] where n > 0, backward_crossed[n <= 3, e in {Fwd}] where n > 0

#! Allow both harmonic and crossed composition with the same interpretation
#! for each degree.
export deduction signature Composition
    extends HarmonicComposition, CrossedComposition
```

## Interpreting a quotation

Since quotations of categories and of meanings have the
same type, the two projections return options: `sign_category` recovers a
category from a sign built with `Atom`, `Over`, and `Under`, and `meaning`
recovers a term from one built with `Atom`, `Apply`, `Abstract`, and
`Bound`.

Bound variables are
[de Bruijn indices](https://en.wikipedia.org/wiki/De_Bruijn_index)
([de Bruijn, 1972](https://doi.org/10.1016/1385-7258(72)90034-0)). The
interpretation of `Bound(0)` thus depends on whether it occurs within an
abstraction. More generally, an index $k$ is well scoped at binding depth
$d$ just in case $0 \le k < d$, and `meaning` returns `None` for a term that
violates the condition anywhere.

```qvr
#! Recover an atomic or complex category, either directly or from the
#! category component of a chart item. A sign such as `Apply(f, a)` yields
#! `None`.
#! example "categories":
#!     expect sign_category(s=Under(Atom("S"), Atom("NP"))) == D.Some(C.Under(C.Atom("S"), C.Atom("NP")))
#!     expect sign_category(s=Apply(Atom("f"), Atom("a"))) == D.None
export define sign_category(s : Sign) : D.Option[C.Category] !{} =
    case s
        Atom(name) =>
            return D.Some(C.Atom(name))
        Over(x, y) =>
            let pair <- both(x, y)
            case pair
                D.Some((cx, cy)) =>
                    return D.Some(C.Over(cx, cy))
                D.None =>
                    return D.None
        Under(x, y) =>
            let pair <- both(x, y)
            case pair
                D.Some((cx, cy)) =>
                    return D.Some(C.Under(cx, cy))
                D.None =>
                    return D.None
        Spanned(x, _) =>
            let c <- sign_category(x)
            return c
        _ =>
            return D.None
where
    define both(x : Sign, y : Sign) : D.Option[C.Category * C.Category] !{} =
        let cx <- sign_category(x)
        let cy <- sign_category(y)
        case (cx, cy)
            (D.Some(a), D.Some(b)) =>
                return D.Some((a, b))
            _ =>
                return D.None

#! Read an atom as a constant of unknown type and `Bound(k)` as a reference
#! to the enclosing abstraction at de Bruijn index k. For a chart item,
#! interpret its meaning component. A slash category or a variable outside
#! the scope of its binder yields `None`.
#! example "application":
#!     expect meaning(s=Spanned(Atom("S"), Apply(Atom("sleeps"), Atom("kim")))) == D.Some(L.App(L.Const("sleeps", L.Unknown("sleeps")), L.Const("kim", L.Unknown("kim"))))
#!     expect meaning(s=Under(Atom("S"), Atom("NP"))) == D.None
export define meaning(s : Sign) : D.Option[L.Lambda.Term] !{} =
    case s
        Spanned(_, m) =>
            let t <- term(m, 0)
            return t
        _ =>
            let t <- term(s, 0)
            return t
where
    define term(m : Sign, depth : Int) : D.Option[L.Lambda.Term] !{} =
        case m
            Atom(name) =>
                return D.Some(L.Const(name, L.Unknown(name)))
            Apply(f, a) =>
                let tf <- term(f, depth)
                let ta <- term(a, depth)
                case (tf, ta)
                    (D.Some(g), D.Some(b)) =>
                        return D.Some(L.App(g, b))
                    _ =>
                        return D.None
            Abstract(_, body) =>
                let tb <- term(body, depth + 1)
                case tb
                    D.Some(t) =>
                        return D.Some(L.Lam(t))
                    D.None =>
                        return D.None
            Variable(Bound(k)) =>
                let found <- index(k, depth)
                return found
            Bound(k) =>
                let found <- index(k, depth)
                return found
            _ =>
                return D.None
    define index(k : Int, depth : Int) : D.Option[L.Lambda.Term] !{} =
        if k >= 0 && k < depth then
            return D.Some(L.Lambda.Term.var(k))
        else
            return D.None

#! Use `Lambda.Term.normalize` to compute the normal form of the
#! interpretation.
#! example "composition and type raising":
#!     expect normal_meaning(s=Apply(Abstract(Bound(0), Apply(Atom("not"), Apply(Atom("sleeps"), Bound(0)))), Atom("kim"))) == D.Some(L.App(L.Const("not", L.Unknown("not")), L.App(L.Const("sleeps", L.Unknown("sleeps")), L.Const("kim", L.Unknown("kim")))))
#!     expect normal_meaning(s=Apply(Abstract(Bound(0), Apply(Variable(Bound(0)), Atom("kim"))), Atom("sleeps"))) == D.Some(L.App(L.Const("sleeps", L.Unknown("sleeps")), L.Const("kim", L.Unknown("kim"))))
#! example "degree two composition takes two arguments in order":
#!     expect normal_meaning(s=Apply(Apply(Abstract(Bound(0), Abstract(Bound(0), Apply(Atom("f"), Apply(Apply(Atom("g"), Bound(1)), Bound(0))))), Atom("a")), Atom("b"))) == D.Some(L.App(L.Const("f", L.Unknown("f")), L.App(L.App(L.Const("g", L.Unknown("g")), L.Const("a", L.Unknown("a"))), L.Const("b", L.Unknown("b")))))
#! example "an abstraction":
#!     expect normal_meaning(s=Apply(Abstract(Bound(0), Apply(Atom("bark"), Variable(Bound(0)))), Atom("rex"))) == D.Some(L.App(L.Const("bark", L.Unknown("bark")), L.Const("rex", L.Unknown("rex"))))
#!     expect normal_meaning(s=Abstract(Bound(0), Abstract(Bound(0), Variable(Bound(1))))) == D.Some(L.Lam(L.Lam(L.Lambda.Term.var(1))))
#!     expect normal_meaning(s=Variable(Bound(0))) == D.None
#!     expect meaning(s=Bound(-1)) == D.None
export define normal_meaning(s : Sign) : D.Option[L.Lambda.Term] !{} =
    let m <- meaning(s)
    case m
        D.Some(t) =>
            let n <- G.normal_meaning[Sign](G.Paired(s, t))
            return D.Some(n)
        D.None =>
            return D.None
```

## Applying a rule directly to terms

The operations below build the term for a rule from the terms of its
premises. For a composition of degree $n$, `compose_term` returns
$\lambda z_n \ldots z_1.\ f\ (g\ z_n \cdots z_1)$, which at $n = 0$ is the
application $f\ g$.

Since $f$ and $g$ may contain free variables, each is shifted past the
binders that the rule introduces. Without the shift, a free variable with
index zero in $g$ would be captured by the innermost new binder. The
[derivation tests](examples/derivations.qvr.md#comparing-terms) place such a
variable in a lexical term to check that it remains free.

In [Multiset-CCG](multiset.qvr.md#composing-across-a-clause-boundary), the
argument that $g$ discharges can occur between two groups of unfilled
arguments of $f$, either of which may be empty. Suppose $f$ still seeks $b$
arguments before the position that $g$ fills and $a$ arguments after it, and
$g$ itself lacks $n$. To preserve the correspondence between argument
positions and semantic roles, `compose_at` inserts the application of $g$ at
that position:

$$\lambda x_1 \ldots x_b\ z_1 \ldots z_n\ y_1 \ldots y_a.\ f\ x_1 \cdots x_b\ (g\ z_1 \cdots z_n)\ y_1 \cdots y_a.$$

`compose_term` is the case $b = a = 0$.

```qvr
#! Interpret B^n as λz1 … zn. f (g z1 … zn). At n = 0 this gives application.
#! Shifting both operands prevents capture of their free variables.
export define compose_term(n : Int, f : L.Lambda.Term, g : L.Lambda.Term) : D.Option[L.Lambda.Term] !{} =
    compose_at(0, n, 0, f, g)

#! Transfer the n arguments of the secondary functor at the position it fills
#! in the primary. In Multiset-CCG, unfilled roles may occur on either side
#! of this position.
export define compose_at(before : Int, n : Int, after : Int, f : L.Lambda.Term, g : L.Lambda.Term) : D.Option[L.Lambda.Term] !{} =
    if before < 0 || n < 0 || after < 0 then
        return D.None
    else
        let total = before + n + after
        let primary <- L.Lambda.Term.shift(f, 0, total)
        let secondary <- L.Lambda.Term.shift(g, 0, total)
        let prefix <- arguments(before, total, primary)
        let inserted <- arguments(n, n + after, secondary)
        let body <- arguments(after, after, L.App(prefix, inserted))
        let result <- abstract_n(total, body)
        return D.Some(result)

define arguments(k : Int, remaining : Int, term : L.Lambda.Term) : L.Lambda.Term !{} =
    if k == 0 then
        return term
    else
        arguments(k - 1, remaining - 1, L.App(term, L.Lambda.Term.var(remaining - 1)))

define abstract_n(k : Int, term : L.Lambda.Term) : L.Lambda.Term !{} =
    if k == 0 then
        return term
    else
        let wrapped <- abstract_n(k - 1, L.Lam(term))
        return wrapped
```

## Sharing and embedding

In $\mathbf{S}$, both $f$ and $g$ apply to the same variable $z$, giving
$\lambda z.\ f\ z\ (g\ z)$. In D, the argument of $f$ is a function formed
by composing $g$ with a third function $h$, giving
$\lambda h.\ f\ (\lambda z.\ g\ (h\ z))$. Suppose $g$ takes an argument of
type $\tau(W)$ and $h$ maps $\tau(Z)$ to $\tau(W)$. For $z$ of type
$\tau(Z)$, it follows that $g$ applies to $h\ z$, which is the
parenthesization of [Hoyt and Baldridge (2008, (1)–(2))](https://aclanthology.org/P08-1038/)
implicit in their derivation in (41).

`lifted_term` generalizes D to an embedded functor with $n$ arguments,
abstracting over each inside the argument of $f$:

$$\lambda h.\ f\ (\lambda z_n \ldots z_1.\ g\ (h\ z_n \cdots z_1)).$$

It requires $n \ge 1$. `raise_term` gives $\lambda p.\ p\ a$ for type
raising.

```qvr
#! The same variable occurs twice in the interpretation of S, λz. (f z) (g
#! z).
export define substitute_term(f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    let primary <- L.Lambda.Term.shift(f, 0, 1)
    let secondary <- L.Lambda.Term.shift(g, 0, 1)
    let z = L.Lambda.Term.var(0)
    return L.Lam(L.App(L.App(primary, z), L.App(secondary, z)))

#! In the interpretation of D, λh. f (λz. g (h z)), the argument of f is g ∘
#! h.
export define distribute_term(f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    lift(1, f, g)

#! Abstract over each of the n transferred arguments inside the argument of
#! f.
export define lifted_term(n : Int, f : L.Lambda.Term, g : L.Lambda.Term) : D.Option[L.Lambda.Term] !{} =
    if n < 1 then
        return D.None
    else
        let t <- lift(n, f, g)
        return D.Some(t)

define lift(n : Int, f : L.Lambda.Term, g : L.Lambda.Term) : L.Lambda.Term !{} =
    let primary <- L.Lambda.Term.shift(f, 0, 1)
    let secondary <- L.Lambda.Term.shift(g, 0, n + 1)
    let hz <- arguments(n, n, L.Lambda.Term.var(n))
    let inner <- abstract_n(n, L.App(secondary, hz))
    return L.Lam(L.App(primary, inner))

export define raise_term(x : L.Lambda.Term) : L.Lambda.Term !{} =
    let argument <- L.Lambda.Term.shift(x, 0, 1)
    return L.Lam(L.App(L.Lambda.Term.var(0), argument))
```

The terms defined here are the ones the [proof checker](proof.qvr.md#licensing-a-binary-step)
assigns at each step of a derivation, and the
[dependency analysis](dependencies.qvr.md) reads the relations among the
words of a derivation off their normal forms. For the category that each
rule derives, see the [category operations](rules.qvr.md).

## References

- de Bruijn, N. G. (1972). Lambda calculus notation with nameless dummies, a tool for automatic formula manipulation, with application to the Church-Rosser theorem. *Indagationes Mathematicae (Proceedings)*, 75(5), 381–392. [doi:10.1016/1385-7258(72)90034-0](https://doi.org/10.1016/1385-7258(72)90034-0)
- Eisner, J. (1996). Efficient normal-form parsing for combinatory categorial grammar. *34th Annual Meeting of the Association for Computational Linguistics*, 79–86. [doi:10.3115/981863.981874](https://doi.org/10.3115/981863.981874)
- Hoyt, F., & Baldridge, J. (2008). A logical basis for the D combinator and normal form in CCG. *Proceedings of ACL-08: HLT*, 326–334. [aclanthology.org/P08-1038](https://aclanthology.org/P08-1038/)
- Steedman, M. (2000). *The syntactic process*. MIT Press. [doi:10.7551/mitpress/6591.001.0001](https://doi.org/10.7551/mitpress/6591.001.0001)
