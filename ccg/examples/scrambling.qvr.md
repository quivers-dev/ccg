# Checking argument and information structure

The [Multiset-CCG charts](word_order.qvr.md) can assign different numbers of
proofs to different orders of the same three words. Does word order also
affect their interpretation? It should not: in a language with scrambling,
the orders of a verb and its arguments differ in information structure and
agree in who did what to whom. To check this, we replay each order with the
[operations on single constituents](../multiset.qvr.md#which-argument-fills-which-role)
and compare the normalized meanings. The helper `result` applies the last
argument and returns the meaning if the argument multiset is then empty.

```qvr
import ccg.multiset as M
import categorial as C
import grammar.sign as G
import std.data as D
import std.syntax.lambda as L

define allow(y : C.Category) : Bool !{} =
    return true

define clauses_only(y : C.Category) : Bool !{} =
    C.Category.eq(y, C.Atom("clause"))

define word(x : C.Category, m : L.Lambda.Term) : M.Predicate !{} =
    return M.Frame(M.Complete(x), m)

define result(first : D.Option[M.Predicate], side : C.Direction, index : Int, second : M.Predicate) : D.Option[L.Lambda.Term] !{} =
    case first
        D.Some(a) =>
            let combined <- M.combine(side, index, allow, a, second)
            case combined
                D.Some(b) =>
                    let finished <- M.finish(b)
                    case finished
                        D.Some(G.Paired(_, t)) =>
                            return D.Some(t)
                        D.None =>
                            return D.None
                D.None =>
                    return D.None
        D.None =>
            return D.None
```

## The six transitive orders

We adapt the contrast in [Hoffman (1995, (1), (6)–(7))](https://doi.org/10.3115/976973.977008)
using two case labels and two constants. The verb has the category
$s \lbrace \mathit{nom}, \mathit{acc} \rbrace$ with neither argument
restricted in direction, and its meaning $f$ takes the nominative first.
Whether the subject and object precede the verb, flank it, or follow it, the
interpretation should be $f\ a\ b$, with the nominative filling the first
role and the accusative the second.

The last three expectations are rejections. An incomplete predicate has no
propositional meaning, an accusative does not fit the nominative slot, and
an index beyond the last slot names no slot.

```qvr
test "six transitive orders preserve both argument roles" =
    let nom = C.Atom("nom")
    let acc = C.Atom("acc")
    let a = L.Const("a", L.Base("e"))
    let b = L.Const("b", L.Base("e"))
    let f = L.Const("f", L.Unknown("f"))
    let subject = word(nom, a)
    let object_word = word(acc, b)
    let v = M.Frame(M.Group(M.Complete(C.Atom("s")), D.Cons(M.Need(D.None, nom), D.Cons(M.Need(D.None, acc), D.Nil))), f)
    let meaning = L.App(L.App(f, a), b)
    let ov = M.combine(C.Left, 1, allow, v, object_word)
    let sv = M.combine(C.Left, 0, allow, v, subject)
    let vo = M.combine(C.Right, 1, allow, v, object_word)
    let vs = M.combine(C.Right, 0, allow, v, subject)
    expect result(ov, C.Left, 0, subject) == D.Some(meaning)
    expect result(sv, C.Left, 0, object_word) == D.Some(meaning)
    expect result(sv, C.Right, 0, object_word) == D.Some(meaning)
    expect result(ov, C.Right, 0, subject) == D.Some(meaning)
    expect result(vs, C.Right, 0, object_word) == D.Some(meaning)
    expect result(vo, C.Right, 0, subject) == D.Some(meaning)
    expect M.finish(v) == D.None
    expect M.combine(C.Left, 0, allow, v, object_word) == D.None
    expect M.combine(C.Left, 2, allow, v, object_word) == D.None
```

## Multiplicity

If both roles require the same category, filling one role or the other with a
particular argument changes the interpretation: the same two words yield
$f\ a\ b$ or $f\ b\ a$ according to the index the first of them fills. The
restriction on which side the argument can occur on holds for both
occurrences of the category.

```qvr
test "identical categories remain distinct, and directional requirements constrain each role" =
    let x = C.Atom("x")
    let a = L.Const("a", L.Base("e"))
    let b = L.Const("b", L.Base("e"))
    let f = L.Const("f", L.Unknown("f"))
    let role = M.Need(D.Some(C.Left), x)
    let v = M.Frame(M.Group(M.Complete(C.Atom("s")), D.Cons(role, D.Cons(role, D.Nil))), f)
    expect M.combine(C.Right, 0, allow, v, word(x, a)) == D.None
    expect result(M.combine(C.Left, 0, allow, v, word(x, a)), C.Left, 0, word(x, b)) == D.Some(L.App(L.App(f, a), b))
    expect result(M.combine(C.Left, 1, allow, v, word(x, a)), C.Left, 0, word(x, b)) == D.Some(L.App(L.App(f, b), a))
```

## Clause boundaries

An embedded predicate can take a genitive argument on the far side of the
matrix predicate if the two predicates
[compose](../multiset.qvr.md#composing-across-a-clause-boundary). The
interpretation, $\mathit{know}\ a\ (\mathit{go}\ b)$, assigns the genitive
to the embedded predicate. Placing its argument in a nested group blocks the
derivation, since a nested group is not available for transfer. The nominal
modification case tests a separate restriction on the intermediate category
in (8c) of the paper, which here admits only clauses.

```qvr
define finish_pair(merged : D.Option[M.Predicate], subject : M.Predicate, genitive : M.Predicate) : D.Option[L.Lambda.Term] !{} =
    case merged
        D.Some(v) =>
            let with_gen <- M.combine(C.Right, 1, allow, v, genitive)
            result(with_gen, C.Left, 0, subject)
        D.None =>
            return D.None

test "composition exposes an embedded subject while a nested argument group blocks it" =
    let nom = C.Atom("nom")
    let gen = C.Atom("gen")
    let clause = C.Atom("clause")
    let a = L.Const("a", L.Base("e"))
    let b = L.Const("b", L.Base("e"))
    let f = L.Const("know", L.Unknown("f"))
    let g = L.Const("go", L.Unknown("g"))
    let matrix = M.Frame(M.Group(M.Complete(C.Atom("s")), D.Cons(M.Need(D.None, nom), D.Cons(M.Need(D.None, clause), D.Nil))), f)
    let inner = M.Group(M.Complete(clause), D.Cons(M.Need(D.None, gen), D.Nil))
    let embedded = M.Frame(inner, g)
    let merged = M.combine(C.Left, 1, clauses_only, matrix, embedded)
    expect finish_pair(merged, word(nom, a), word(gen, b)) == D.Some(L.App(L.App(f, a), L.App(g, b)))
    expect M.combine(C.Left, 1, allow, matrix, word(gen, b)) == D.None
    let island = M.Frame(M.Group(inner, D.Cons(M.Need(D.None, nom), D.Nil)), g)
    expect M.combine(C.Left, 1, clauses_only, matrix, island) == D.None
    let modifier = M.Frame(M.Group(M.Complete(nom), D.Cons(M.Need(D.None, nom), D.Nil)), g)
    expect M.combine(C.Left, 0, clauses_only, matrix, modifier) == D.None
```

## Ordering categories

Even if the argument structure licenses a subject, the
[ordering category](../multiset.qvr.md#information-structure) can rule it
out if it occurs on the wrong side or has an incomplete ordering category of
its own. A position can be skipped if it has a default interpretation. Once
two constituents with a common discourse category are complete, they can
combine by identity.

```qvr
test "a surface step has to satisfy both argument and ordering requirements" =
    let n = C.Atom("N")
    let s = C.Atom("S")
    let i = C.Atom("I")
    let focus = C.Atom("focus")
    let a = L.Const("a", L.Base("e"))
    let f = L.Const("f", L.Unknown("f"))
    let frame = M.Frame(M.Group(M.Complete(s), D.Cons(M.Need(D.None, n), D.Nil)), f)
    let pos = M.Require(C.Left, focus, D.None)
    let order = M.Template(i, D.Cons(pos, D.Nil), f)
    let v = M.Paired(frame, order)
    let x = M.Paired(word(n, a), M.Template(focus, D.Nil, a))
    let done = M.Paired(word(s, L.App(f, a)), M.Template(i, D.Nil, L.App(f, a)))
    expect M.join(C.Left, 0, allow, M.Attach(C.Left), x, v) == D.Some(done)
    expect M.join(C.Right, 0, allow, M.Attach(C.Right), v, x) == D.None
    expect M.join(C.Left, 0, allow, M.Attach(C.Left), M.Paired(word(n, a), order), v) == D.None
    expect M.skip(v) == D.None
    let optional = M.Require(C.Right, C.Atom("ground"), D.Some(a))
    expect M.skip(M.Paired(frame, M.Template(i, D.Cons(optional, D.Cons(pos, D.Nil)), f))) == D.Some(M.Paired(frame, M.Template(i, D.Cons(pos, D.Nil), L.App(f, a))))
    let modifier = M.Paired(frame, M.Template(focus, D.Nil, f))
    expect M.join(C.Left, 0, allow, M.Identity(f), x, modifier) == D.Some(M.Paired(word(s, L.App(f, a)), M.Template(focus, D.Nil, L.App(L.App(f, a), f))))
    expect M.join(C.Left, 0, allow, M.Identity(f), x, v) == D.None
```

## References

- Hoffman, B. (1995). Integrating "free" word order syntax and information structure. *Seventh Conference of the European Chapter of the Association for Computational Linguistics*, 245–252. [doi:10.3115/976973.977008](https://doi.org/10.3115/976973.977008)
