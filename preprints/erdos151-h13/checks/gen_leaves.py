"""The 4497 leaves of the three count triples at 131 edges as Lean modules.

Input: base_refutations.json of this directory (one Farkas certificate per class of
renamings of (8, 16, 36), (8, 17, 36) and (7, 19, 36)), in the order of the file.
For every class the module holds the configuration (the blank, the singletons of
the private groups that are not empty, and the distinct labels of two or three
marks, with the sizes of their classes), the ordered edge total 262, the unknowns
and the rows and integer multipliers of the leaf.  The kernel checks every leaf in parts.  An
entry with one alternative gives a tree with two leaves, checked whole.  Every
Python row is converted to the Lean conventions of RamseyClassRows and converted
back, and the conversion is compared with the Python row, as gen_trees.py does for
the 21 trees at 132 edges.

usage: python3 -IB gen_leaves.py [certificates json] [empty directory] [per module] [triples]
"""
from fractions import Fraction
from math import lcm
import itertools
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_trees as G  # noqa: E402
from label_classes import MARKS, floor, key, system  # noqa: E402
from silent_classes import alternative, unknowns  # noqa: E402
size = G.size  # noqa: E402
import base_refutations as B  # noqa: E402

EDGES = 131
TOTAL = 2 * EDGES
TRIPLES = [(8, 16, 36), (8, 17, 36), (7, 19, 36)]
CH = 32


def lean_label(c):
    if not c:
        return "(∅ : Finset (Fin 6))"
    return "{" + ", ".join(str(a) for a in c) + "}"


def system_kinds(classes):
    """The rows of `label_classes.system` at 131 edges, each with its Lean kind, in the same order."""
    blanks = classes.get((), 0)
    group = {a: classes.get((a,), 0) for a in MARKS}
    pairs = [key(a, b) for a, b in itertools.combinations(classes, 2) if not set(a) & set(b)]
    if blanks > 1:
        pairs.append(((), ()))
    out = [(({p: 1 for p in pairs}, "=", EDGES), ("total",))]
    for a in classes:
        cap = classes[a] * (8 if not a else 9 - len(a))
        degree = {p: p.count(a) for p in pairs if a in p}
        out.append(((degree, "<=", cap), ("cap", a)))
    for p in pairs:
        a, b = p
        out.append((({p: 1}, "<=", classes[a] * (classes[b] - 1) // 2 if a == b else classes[a] * classes[b]),
                    ("paircap", a, b)))
    for r in range(7):
        for K in itertools.combinations(MARKS, r):
            inside = [a for a in classes if set(a) <= set(K)]
            order = sum(classes[a] for a in inside)
            labels = sum(len(a) * classes[a] for a in inside)
            span = {p: 1 for p in pairs if p[0] in inside and p[1] in inside}
            f = floor(3 + r, order + r)
            out.append((({}, ">=", 1), ("impossiblefloor", K)) if f is None else ((span, ">=", f - labels), ("floor", K)))
            f2 = floor(min(8, 3 + r), order)
            out.append((({}, ">=", 1), ("impossibleinnerfloor", K)) if f2 is None else ((span, ">=", f2), ("innerfloor", K)))
    for a in MARKS:
        if blanks and group[a] >= 2:
            need = {4: max(blanks, 2 * blanks - 4), 3: blanks - 2, 2: blanks - 5}[group[a]]
            out.append((({key((), (a,)): 1}, ">=", need), ("contact", a)))
    for a, b in itertools.combinations(MARKS, 2):
        if group[a] and group[b]:
            out.append((({key((a,), (b,)): 1}, ">=", group[a] + group[b] - 5 + ((a, b) in classes)),
                        ("pair", a, b)))
        if (a, b) in classes and blanks + group[a] + group[b] >= 14:
            out.append((({key((), (a, b)): 1}, ">=", classes[a, b]), ("nosilent", a, b)))
    for a in classes:
        for c in MARKS:
            if c not in a:
                out.append((({p: 1 for p in pairs if a in p and c in (p[1] if p[0] == a else p[0])}, ">=", classes[a]),
                            ("sees", a, c)))
    return out


def classify_all(classes):
    """The kinds of the base rows, with the rows of `system` compared in the same order."""
    base = system(classes, EDGES)
    sk = system_kinds(classes)
    assert len(base) == len(sk), (len(base), len(sk))
    for (co, rel, rhs), ((co2, rel2, rhs2), _) in zip(base, sk):
        assert co == co2 and rel == rel2 and rhs == rhs2, (rel, rhs, rel2, rhs2)
    return [(k, rel) for (_, rel, _), (_, k) in zip(base, sk)]


def index_kind(k, labels, index, n):
    """Translate a label-based kind into index-based Lean source."""
    t = k[0]
    idx = lambda c: index[c]  # noqa: E731
    T_of = lambda K: [i for i, c in enumerate(labels) if set(c) <= set(K)]  # noqa: E731
    flist = lambda T: "[" + ", ".join(str(x) for x in T) + "]"  # noqa: E731
    f = lambda x: f"({x} : Fin {n})"  # noqa: E731
    if t == "total":
        return ".total"
    if t == "cap":
        return f".cap {idx(k[1])}"
    if t == "paircap":
        return f".paircap {idx(k[1])} {idx(k[2])}"
    if t in ("floor", "innerfloor", "impossiblefloor", "impossibleinnerfloor"):
        return f".{ {'floor': 'floor', 'innerfloor': 'innerFloor', 'impossiblefloor': 'impossibleFloor', 'impossibleinnerfloor': 'impossibleInnerFloor'}[t] } {G.label_finset(k[1])} {flist(T_of(k[1]))}"
    if t == "contact":
        return f".contact {idx(())} {idx((k[1],))}"
    if t == "pair":
        a, b = k[1], k[2]
        d = f"some {idx((a, b))}" if (a, b) in labels else "none"
        return f".pair {idx((a,))} {idx((b,))} ({d} : Option (Fin {n}))"
    if t == "nosilent":
        a, b = k[1], k[2]
        return f".nosilent {idx(())} {idx((a, b))} {idx((a,))} {idx((b,))}"
    if t == "sees":
        c, i = k[1], k[2]
        R = [x for x, lab in enumerate(labels) if i in lab]
        return f".sees {idx(c)} {i} {flist(R)}"
    if t == "hit":
        return f".hit {idx(())} {idx(k[1:])}"
    if t == "silent":
        return f".silent {idx(())} {idx(k[1:])} {flist(T_of(k[1:]))}"
    raise ValueError(k)


def row_of(kind, classes):
    """The Lean row (coefficients over ordered pairs, bound) of a kind."""
    t = kind[0]
    if t == "total":
        return None, TOTAL
    if t == "innerfloor":
        K = kind[1]
        inside = [c for c in classes if set(c) <= set(K)]
        f = floor(min(8, 3 + len(K)), sum(classes[c] for c in inside))
        return (lambda p: 1 if set(p[0]) <= set(K) and set(p[1]) <= set(K) else 0), 2 * f
    if t == "impossibleinnerfloor":
        return (lambda p: 0), 1
    if t == "contact":
        (a,) = kind[1:]
        g = size(classes, (a,))
        b = size(classes, ())
        need = 2 * b - 4 if g == 4 else (b - 2 if g == 3 else b - 5)
        return (lambda p: 1 if p in (((), (a,)), ((a,), ())) else 0), 2 * need
    return G.row_of(("floor" if t == "impossiblefloor" else t,) + tuple(kind[1:]), classes) if t == "impossiblefloor" else G.row_of(kind, classes)


def all_pairs(classes):
    labels = list(classes.keys())
    return [(c, d) for c in labels for d in labels]


def convert(kind, classes):
    coeff, bound = row_of(kind, classes)
    U = all_pairs(classes)
    if kind[0] == "total":
        return {p: (1 if G.unknown(p) else 0) for p in U}, bound
    return {p: (coeff(p) if G.unknown(p) else 0) for p in U}, bound


def build(entry, triple):
    """Return the Lean description of one representative: labels, sizes, and the entries of its
    leaf, or for one alternative the double and the entries of both leaves."""
    groups, labels, leaf = entry
    if "double" in leaf:
        double = tuple(leaf["double"])
        labels_list, sizes, hit = build_leaf(groups, labels, leaf["hit"]["farkas"], triple, ("hit",) + double)
        _, _, silent = build_leaf(groups, labels, leaf["silent"]["farkas"], triple, ("silent",) + double)
        return labels_list, sizes, (double, hit, silent)
    return build_leaf(groups, labels, leaf["farkas"], triple, None)


def build_leaf(groups, labels, leaf, triple, path):
    """The labels, sizes and entries of one leaf; `path` is the row of an alternative above it."""
    t = triple[0]
    multi = sorted(set(tuple(lab) for lab in labels), key=lambda lab: (len(lab), lab))
    classes = B.classes_of(t, groups, sorted((tuple(lab) for lab in labels), key=lambda lab: (len(lab), lab)))
    base = system(classes, EDGES)
    kinds = classify_all(classes)
    if path is not None:
        row = alternative(classes, path[1:], path[0] == "silent")
        assert row[0], "the silent case is possible"
        base = base + [row]
        kinds = kinds + [(path, row[1])]
    ms = [Fraction(m) for _, m in leaf]
    den = 1
    for m in ms:
        den = lcm(den, m.denominator)
    entries = []      # (kind, neg, q)
    rows = []         # for the exact check: (coeff dict over ordered pairs, bound)
    for (idx, m), mf in zip(leaf, ms):
        m = Fraction(m)
        k, rel = kinds[idx]
        cd, b = convert(k, classes)
        if rel == "<=":
            # an upper bound is already a lower bound in the Lean conventions: keep `.pos`
            assert m <= 0
            q = int(-m * den); neg = False
        elif rel == ">=":
            assert m >= 0
            q = int(m * den); neg = False
        else:
            assert m != 0
            neg = m < 0
            if neg:
                cd, b = {p: -v for p, v in cd.items()}, -b
            q = int(abs(m) * den)
        assert q > 0, (idx, m, den)
        rows.append((cd, b))
        entries.append((k, neg, q))
    assert G.farkas_ok(rows, [e[2] for e in entries]), "leaf"
    # the conversion equals twice the Python row
    for (k, rel), row in zip(kinds, base):
        cd, b = convert(k, classes)
        pd, pb = G.to_python(cd, b)
        co, _, rhs = row
        if co == {}:
            # a row without unknowns is trivial in Python: an impossible floor has bound
            # one in both conventions, and any other row has twice the size in Lean
            if k[0] in ("impossiblefloor", "impossibleinnerfloor"):
                assert rel == ">=" and rhs == 1 and pd == {} and b == 1, (k, pd, b, rhs)
            else:
                assert rel == ">=" and pd == {} and b == 2 * rhs, (k, pd, b, rhs)
            continue
        if rel == "<=":
            expected = {p: Fraction(-2 * v) for p, v in co.items()}
            assert pd == expected and pb == -rhs, (k, pd, expected, pb, rhs)
        else:
            expected = {p: Fraction(2 * v) for p, v in co.items()}
            assert pd == expected and pb == rhs, (k, pd, expected, pb, rhs)
    # A private group that is empty is not listed: its class has no vertices, so
    # it has no unknowns and no rows, exactly as in the check's system of rows.
    singles = [a for a in range(6) if groups[a] > 0]
    labels_list = [()] + [(a,) for a in singles] + list(multi)
    sizes = [t] + [groups[a] for a in singles] + [classes[c] for c in multi]
    assert [tuple(l) for l in labels_list] == list(classes.keys()), "positions"
    return labels_list, sizes, entries


def masks_of(kind, labels):
    """The bit masks of the lists of positions of a kind, as `Kind.listsN` and `Cnt.bitmask` give them."""
    t = kind[0]
    if t in ("floor", "innerfloor"):
        T = [i for i, c in enumerate(labels) if set(c) <= set(kind[1])]
        return [sum(1 << x for x in T)]
    if t == "sees":
        R = [i for i, c in enumerate(labels) if kind[2] in c]
        return [sum(1 << x for x in R)]
    return []


def entry_lines(entries, labels):
    """The rows and multipliers of a leaf, three on a line."""
    n = len(labels)
    index = {c: x for x, c in enumerate(labels)}
    out = []
    for start in range(0, len(entries), 3):
        txt = ", ".join(f"(.{'neg' if neg else 'pos'} ({index_kind(kind, labels, index, n)}), {q})"
                        for kind, neg, q in entries[start:start + 3])
        out.append("    " + txt + ("," if start + 3 < len(entries) else ""))
    return out


def config_lines(cg, i, labels, sizes):
    """The configuration of a representative."""
    return [f"/-- The labels, the sizes of their classes and the ordered edge total of",
            f"representative {i}. A private group that is empty is not listed. -/",
            f"def {cg} : Config :=",
            "  ⟨[" + ", ".join(lean_label(c) for c in labels) + "],",
            "   [" + ", ".join(str(x) for x in sizes) + f"], {TOTAL}⟩", "",
            "/-- The numerals of the statements below refer to this order. -/",
            f"instance {cg}_nz : NeZero {cg}.n := ⟨by decide⟩", ""]


def plain_lines(cg):
    return ["/-- The configuration lists the blank and the singletons of its private",
            "groups that are not empty, lists no label twice, lists only the blank,",
            "singletons and labels of at least two marks, and gives a positive size to",
            "every class. -/",
            f"theorem {cg}_plainE : {cg}.plainE := by",
            "  decide +kernel", ""]


def tree_lines(cg, i, labels, sizes, entries):
    """A representative with one alternative: a tree with two leaves, checked whole."""
    double, hit, silent = entries
    n = len(labels)
    index = {c: x for x, c in enumerate(labels)}
    inside = ", ".join(str(x) for x, c in enumerate(labels) if set(c) <= set(double))
    lines = config_lines(cg, i, labels, sizes)
    for name, what, leaf in (("hit", "every vertex of the double has a blank neighbor", hit),
                             ("silent", "some vertex of the double has none", silent)):
        lines += [f"/-- The rows and integer multipliers of the leaf in which {what}. -/",
                  f"def {cg}_{name} : List (Row {n} × ℤ) :=", "  ["] + entry_lines(leaf, labels) + ["  ]", ""]
    return lines + plain_lines(cg) + [
        f"/-- The alternative at the double {{{double[0]}, {double[1]}}}. -/",
        f"def {cg}_tree : Tree {cg}.n :=",
        f"  .alt 0 ({index[double]} : Fin {n}) ([{inside}] : List (Fin {n})) (.leaf {cg}_hit) (.leaf {cg}_silent)", "",
        "/-- The alternative names the blank and a double. -/",
        f"theorem {cg}_well : {cg}_tree.wellFormed {cg} = true := by",
        "  decide +kernel", "",
        "/-- The kernel has checked the certificates of both leaves. -/",
        f"theorem {cg}_checked : ∀ l ∈ {cg}_tree.leaves {cg} [], Leaf.check {cg} l.1 l.2 = true :=",
        f"  List.all_eq_true.mp (by decide +kernel :",
        f"    (({cg}_tree.leaves {cg} []).all fun l => Leaf.check {cg} l.1 l.2) = true)", ""]


def emit_module(path, name, triple_idx, start, items, docs):
    """One module with the representatives `start` .. of one triple."""
    lines = ["import MathProofs.Erdos151.RamseyClassFast", "",
             f"/-! Representatives {start} to {start + len(items) - 1} of the count triple{docs} at 131 edges.",
             "Every representative is a configuration with one leaf whose certificate the kernel",
             "checks in parts: the entries, the unknowns in chunks (by the values of their positions and",
             "the bit masks of their lists), and the remaining conditions. The unknowns are listed once;",
             "the chunks are cuts of that list. -/", "",
             "open Erdos151", "", "namespace Erdos151", ""]
    for off, (labels, sizes, entries) in enumerate(items):
        i = start + off
        cg = f"base{triple_idx}_{i:04d}"
        n = len(labels)
        if isinstance(entries, tuple):
            lines += tree_lines(cg, i, labels, sizes, entries)
            continue
        index = {c: x for x, c in enumerate(labels)}
        unk = [(a, b) for a in range(n) for b in range(n) if not (set(labels[a]) & set(labels[b]))]
        flit = lambda p: f"(({p[0]} : Fin {n}), ({p[1]} : Fin {n}))"  # noqa: E731
        chunks = [unk[c0:c0 + CH] for c0 in range(0, len(unk), CH)]
        cuts = [f"(List.take {CH} {cg}_U)" if j == 0 else f"(List.take {CH} (List.drop {j * CH} {cg}_U))" for j in range(len(chunks))]
        lines += config_lines(cg, i, labels, sizes)
        lines += ["/-- The unknowns: the pairs of positions with disjoint labels. -/",
                  f"def {cg}_U : List (Fin {cg}.n × Fin {cg}.n) :=",
                  "  [" + ", ".join(flit(p) for p in unk) + "]", "",
                  f"theorem {cg}_unknowns : {cg}.unknownList = {cg}_U := by",
                  "  decide +kernel", "",
                  "/-- The rows and integer multipliers of the leaf. -/",
                  f"def {cg}_leaf : List (Row {n} × ℤ) :=",
                  "  ["]
        lines += entry_lines(entries, labels)
        lines += ["  ]", "",
                  "/-- The bit masks of the lists of positions of the entries of the leaf. -/",
                  f"def {cg}_leafM : List (List ℕ) :=",
                  "  [" + ", ".join("[" + ", ".join(str(m) for m in masks_of(kind, labels)) + "]" for kind, neg, q in entries) + "]", "",
                  "/-- The masks are those of the entries. -/",
                  f"theorem {cg}_leafM_ok : {cg}_leafM = {cg}_leaf.map (fun e => e.1.kind.masksN) := by",
                  "  decide +kernel", "",
                  *plain_lines(cg),
                  "/-- The labels of the configuration are distinct. -/",
                  f"theorem {cg}_inj : Function.Injective {cg}.lab := by",
                  "  decide +kernel", "",
                  "/-- The entries of the leaf are well formed. -/",
                  f"theorem {cg}_ok : Leaf.okPart {cg} [] {cg}_leaf = true := by",
                  "  decide +kernel", ""]
        for j, cut in enumerate(cuts):
            lines += [f"/-- The multipliers give nonpositive combined coefficients on chunk {j}. -/",
                      f"theorem {cg}_chunk{j} : Leaf.unkPartM {cg}_leaf {cg}_leafM {cut} = true := by",
                      "  decide +kernel", ""]
        lines += ["/-- The multipliers are nonnegative and the combined bound is positive. -/",
                  f"theorem {cg}_rest : Leaf.restPart {cg} {cg}_leaf = true := by",
                  "  decide +kernel", "",
                  "/-- The kernel has checked the certificate of the leaf. -/",
                  f"theorem {cg}_checked : Leaf.check {cg} [] {cg}_leaf = true := by",
                  f"  refine Leaf.check_ofM (cfg := {cg}) (ok := {cg}_leaf) (chunks := [" + ", ".join(cuts) + f"]) {cg}_ok rfl ?_ {cg}_leafM_ok ?_ {cg}_rest",
                  f"  · rw [{cg}_unknowns]",
                  "    decide",
                  "  · intro c hc"]
        for j in range(len(chunks)):
            if j < len(chunks) - 1:
                lines.append("    rcases List.mem_cons.mp hc with rfl | hc")
                lines.append(f"    · exact {cg}_chunk{j}")
            else:
                lines.append("    rcases List.mem_singleton.mp hc with rfl")
                lines.append(f"    exact {cg}_chunk{j}")
        lines.append("")
    lines.append("end Erdos151")
    path.write_text("\n".join(lines) + "\n")


def main():
    certs = json.loads(Path(sys.argv[1] if len(sys.argv) > 1 else HERE / 'base_refutations.json').read_text())
    dest = Path(sys.argv[2] if len(sys.argv) > 2 else HERE / 'leaves')
    per = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    which = [int(x) for x in sys.argv[4].split(',')] if len(sys.argv) > 4 else [0, 1, 2]
    dest.mkdir(parents=True, exist_ok=True)
    for q in which:
        T = TRIPLES[q]
        entries = certs[str(T)]
        items = [build(e, T) for e in entries]
        kinds = {}
        every = [leaf for _, _, es in items for leaf in (es[1:] if isinstance(es, tuple) else [es])]
        assert not any(k == ("total",) and not neg for es in every for k, neg, _ in es), "lower total"
        for es in every:
            for k, neg, _ in es:
                kinds[k[0] + ('-' if neg else '+')] = kinds.get(k[0] + ('-' if neg else '+'), 0) + 1
        print(T, len(items), 'entries', sum(map(len, every)), kinds, flush=True)
        for start in range(0, len(items), per):
            mod = f"RamseyBase131T{q}M{start // per:03d}"
            emit_module(dest / f"{mod}.lean", mod, q, start, items[start:start + per], f" {T}")
    print("done")


if __name__ == "__main__":
    main()
