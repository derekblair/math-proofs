"""Convert the 21 certificate trees of silent_classes.json into the Lean
conventions of RamseySilentTrees.lean and verify them again in exact
arithmetic.

Conventions. The unknowns are the ordered pairs (c,d) of label classes
and their values are `links A (cls c) (cls d)`, so each unordered pair
of distinct classes appears twice and the pair of blanks carries the
degree sum of the blank class. Every Python row is doubled: an
unordered pair (c,d), c != d, then has coefficient 2*alpha on both
ordered pairs, and the blank pair keeps coefficient alpha. Each row is
normalised to `coeff . val >= bound`. Multipliers are scaled per leaf
to integers. A configuration lists its labels (the blank, the six
singletons and the distinct double labels), the sizes of their classes
(six blanks, the private groups 4, 4, 3, 3, 3, 3 and the multiplicities
of the double labels) and the ordered edge total 264. The output is a
Lean file with the 21 configurations and their trees; the Lean kernel
re-checks every certificate.
"""
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
CHECKS = (HERE if (HERE / "silent_classes.py").exists() else
        HERE.parents[1] / "worktrees/math-formalize11-179-opus/preprints/erdos151-h13/checks")
sys.path.insert(0, str(CHECKS))
from label_classes import MARKS, floor  # noqa: E402
from silent_classes import alternative, unknowns  # noqa: E402

EDGES = 132
GROUPS = (4, 4, 3, 3, 3, 3)


def label(a):
    return tuple(sorted(a))


def classes_of(case):
    return {tuple(a): n for a, n in case["classes"]}


def doubles_of(classes):
    return [lab for lab in classes if len(lab) == 2 for _ in range(classes[lab])]


def sizes(classes):
    return classes


def size(classes, c):
    return classes.get(c, 0)


def capval(c):
    return 8 if not c else 9 - len(c)


def least(k, n):
    f = floor(k, n)
    return None if f is None else f


def unknown(p):
    """Only pairs of classes with disjoint labels, and the blank pair itself, can carry edges."""
    return not (set(p[0]) & set(p[1]))


def pair_coeff(c, d, p):
    if c == d:
        return 1 if p == (c, c) else 0
    return 1 if p == (c, d) or p == (d, c) else 0


def row_of(kind, classes):
    """Return (coefficients over ordered pairs, bound) in `coeff . val >= bound` form.

    Upper bounds are negated, so that every row reads as a lower bound."""
    t = kind[0]
    if t == "total":
        return None, 2 * EDGES  # all ones
    if t == "cap":
        (c,) = kind[1:]
        return lambda p: -(1 if p[0] == c else 0) - (1 if p[1] == c else 0), -2 * size(classes, c) * capval(c)
    if t == "paircap":
        c, d = kind[1:]
        if c == d:
            s = size(classes, c)
            return (lambda p: -pair_coeff(c, d, p)), -s * (s - 1)
        return (lambda p: -pair_coeff(c, d, p)), -2 * size(classes, c) * size(classes, d)
    if t == "floor":
        (K,) = kind[1:]
        inside = [c for c in classes if set(c) <= set(K)]
        n = sum(classes[c] for c in inside)
        credit = sum(len(c) * classes[c] for c in inside)
        k = 3 + len(K)
        f = least(k, n + len(K))
        if f is None:
            return (lambda p: 0), 1
        return (lambda p: 1 if set(p[0]) <= set(K) and set(p[1]) <= set(K) else 0), 2 * (f - credit)
    if t == "contact":
        (a,) = kind[1:]
        g = size(classes, (a,))
        t0 = size(classes, ())
        need = 2 * t0 - 4 if g == 4 else t0 - 2
        return (lambda p: 1 if p in (((), (a,)), ((a,), ())) else 0), 2 * need
    if t == "pair":
        a, b = kind[1:]
        delta = 1 if (a, b) in classes else 0
        g = size(classes, (a,)) + size(classes, (b,)) - 5 + delta
        return (lambda p: pair_coeff((a,), (b,), p)), 2 * g
    if t in ("nosilent", "hit"):
        a, b = kind[1:]
        return (lambda p: 1 if p in (((), (a, b)), ((a, b), ())) else 0), 2 * size(classes, (a, b))
    if t == "sees":
        c, i = kind[1:]
        return (lambda p: (1 if p[0] == c and i in p[1] else 0) + (1 if p[2 - 1] == c and i in p[0] else 0)), 2 * size(classes, c)
    if t == "silent":
        a, b = kind[1:]
        K = (a, b)
        return (lambda p: 1 if set(p[0]) <= set(K) and set(p[1]) <= set(K) else 0), 2 * least(4, sum(classes[c] for c in classes if set(c) <= set(K)) - 1)
    if t in ("impossiblesilent", "impossiblefloor"):
        return (lambda p: 0), 1
    if t == "le":
        c, d, k = kind[1:]
        return (lambda p: -pair_coeff(c, d, p)), -2 * k
    if t == "ge":
        c, d, k = kind[1:]
        return (lambda p: pair_coeff(c, d, p)), 2 * (k + 1)
    raise ValueError(kind)


def to_python(coeff, bound):
    """Undo the conversion: (dict over unordered pairs, bound/2) in the Python conventions."""
    pairs = {}
    for p, v in coeff.items():
        if v == 0:
            continue
        a, b = p
        if set(a) & set(b) and a != b:
            # adjacent classes have disjoint labels, so these values are zero and
            # the Python system has no such unknown
            continue
        if a == b and a != ():
            continue
        if a == b:
            # the value on a diagonal pair is the degree sum of the class; it is
            # the blank pair's twice-edges, and zero for a class with a label
            if a == ():
                pairs[((), ())] = pairs.get(((), ()), 0) + 2 * v
            continue
        key = (a, b) if (len(a), a) <= (len(b), b) else (b, a)
        pairs[key] = pairs.get(key, 0) + v
    return pairs, Fraction(bound, 2)


def classify(index, row, classes):
    """Name the Python row at `index` of the base system."""
    co, rel, rhs = row
    items = list(classes.keys())
    if rel == "=":
        return ("total",), rel
    unk = unknowns(classes)
    key = lambda a, b: (a, b) if (len(a), a) <= (len(b), b) else (b, a)  # noqa: E731
    for a in items:
        cap = classes[a] * (8 if not a else 9 - len(a))
        degree = {p: p.count(a) for p in unk if a in p}
        if co == degree and rel == "<=" and rhs == cap:
            return ("cap", a), rel
    for p in unk:
        a, b = p
        if co == {p: 1} and rel == "<=" and rhs == (classes[a] * (classes[b] - 1) // 2 if a == b else classes[a] * classes[b]):
            return ("paircap", a, b), rel
    blanks = classes.get((), 0)
    group = {a: classes.get((a,), 0) for a in MARKS}
    for r in range(7):
        for K in combinations(MARKS, r):
            inside = [a for a in classes if set(a) <= set(K)]
            order = sum(classes[a] for a in inside)
            labels = sum(len(a) * classes[a] for a in inside)
            span = {p: 1 for p in unk if p[0] in inside and p[1] in inside}
            f = floor(3 + r, order + r)
            if co == span and rel == ">=" and f is not None and rhs == f - labels:
                return ("floor", K), rel
            if co == span and rel == ">=" and rhs == floor(min(8, 3 + r), order):
                return ("plainfloor", K), rel
    for a in MARKS:
        if blanks and group[a] >= 2:
            need = {4: max(blanks, 2 * blanks - 4), 3: blanks - 2, 2: blanks - 5}[group[a]]
            if co == {key((), (a,)): 1} and rel == ">=" and rhs == need:
                return ("contact", a), rel
    for a, b in combinations(MARKS, 2):
        if group[a] and group[b] and co == {key((a,), (b,)): 1} and rel == ">=" and rhs == group[a] + group[b] - 5 + ((a, b) in classes):
            return ("pair", a, b), rel
        if (a, b) in classes and blanks + group[a] + group[b] >= 14 and co == {key((), (a, b)): 1} and rel == ">=" and rhs == classes[a, b]:
            return ("nosilent", a, b), rel
    for a in classes:
        for c in MARKS:
            if c not in a:
                r = {p: 1 for p in unk if a in p and c in (p[1] if p[0] == a else p[0])}
                if co == r and rel == ">=" and rhs == classes[a]:
                    return ("sees", a, c), rel
    # impossible rows: the with-marks floor whose order reaches the cutoff
    if co == {} and rel == ">=" and rhs == 1:
        for r in range(7):
            for K in combinations(MARKS, r):
                inside = [a for a in classes if set(a) <= set(K)]
                order = sum(classes[a] for a in inside) + r
                if order >= [1, 3, 6, 9, 14, 18, 24, 30, 37, 44][3 + r]:
                    return ("impossiblefloor", K), rel
    raise ValueError(("unclassified", index, rel, rhs, list(co.items())[:4]))


def all_pairs(classes):
    labels = list(classes.keys())
    return [(c, d) for c in labels for d in labels]


def farkas_ok(rows, mult):
    """rows: list of (coeff dict, bound); mult: list of int. Exact check."""
    assert len(rows) == len(mult)
    total = {}
    bound = 0
    for (co, b), q in zip(rows, mult):
        assert q > 0, q
        for p, v in co.items():
            total[p] = total.get(p, 0) + q * v
        bound += q * b
    return all(v <= 0 for v in total.values()) and bound > 0


def main():
    data = json.loads((CHECKS / "silent_classes.json").read_text())
    from label_classes import system
    out = []
    tally = {"leaves": 0, "entries": 0, "alt": 0, "split": 0}
    for ci, case in enumerate(data["excluded"]):
        classes = classes_of(case)
        assert tuple(classes[(a,)] for a in MARKS) == GROUPS and classes[()] == 6, case
        doubles = doubles_of(classes)
        assert len(doubles) == 8
        U = all_pairs(classes)

        base = system(classes, EDGES)
        kinds = [classify(i, row, classes) for i, row in enumerate(base)]

        def convert(kind):
            """The Lean row for `kind` in `coeff . val >= bound` form."""
            coeff, bound = row_of(kind, classes)
            if kind[0] == "total":
                return {p: (1 if unknown(p) else 0) for p in U}, bound
            return {p: (coeff(p) if unknown(p) else 0) for p in U}, bound

        # consistency: the converted base rows equal twice the Python rows
        for (k, rel), row in zip(kinds, base):
            if k[0] == "plainfloor":
                continue
            cd, b = convert(k)
            pd, pb = to_python(cd, b)
            co, _, rhs = row
            if co == {}:
                assert rel == ">=" and rhs == 1 and pd == {} and b == 1, (ci, k)
                continue
            if rel == "<=":
                expected = {p: Fraction(-2 * v) for p, v in co.items()}
                assert pd == expected and pb == -rhs, (ci, k, pd, expected, pb, rhs)
            else:
                expected = {p: Fraction(2 * v) for p, v in co.items()}
                assert pd == expected and pb == rhs, (ci, k, pd, expected, pb, rhs)

        def walk(t, path):
            if "farkas" in t:
                entries = []
                rows = []
                den = 1
                ms = [Fraction(m) for _, m in t["farkas"]]
                for m in ms:
                    den = lcm(den, m.denominator)
                for idx, m in t["farkas"]:
                    m = Fraction(m)
                    if idx < len(base):
                        k, rel = kinds[idx]
                        assert k[0] != "plainfloor", "a plain floor row is used"
                    else:
                        k, rel = path[idx - len(base)]
                    cd, b = convert(k)
                    if rel == "<=":
                        assert m <= 0
                        q = int(-m * den)
                        neg = False
                    elif rel == ">=":
                        assert m >= 0
                        q = int(m * den)
                        neg = False
                    else:
                        assert m != 0
                        neg = m < 0
                        if neg:
                            cd, b = {p: -v for p, v in cd.items()}, -b
                        q = int(abs(m) * den)
                    assert q > 0
                    rows.append((cd, b))
                    entries.append((k, neg, q))
                assert farkas_ok(rows, [e[2] for e in entries]), (ci, "leaf")
                tally["leaves"] += 1
                tally["entries"] += len(entries)
                return ("leaf", entries)
            if "double" in t:
                lab = tuple(t["double"])
                tally["alt"] += 1
                n_inside = sum(classes[a] for a in classes if set(a) <= set(lab))
                quiet = ("impossiblesilent",) + lab if least(4, n_inside - 1) is None else ("silent",) + lab
                hit = walk(t["hit"], path + [(("hit",) + lab, ">=")])
                sil = walk(t["silent"], path + [(quiet, ">=")])
                return ("alt", lab, hit, sil, quiet[0])
            c, d = tuple(t["var"][0]), tuple(t["var"][1])
            k = t["at"]
            tally["split"] += 1
            low = walk(t["low"], path + [(("le", c, d, k), "<=")])
            high = walk(t["high"], path + [(("ge", c, d, k), ">=")])
            return ("split", c, d, k, low, high)

        tree = walk(case["tree"], [])
        out.append((doubles, tree))
    print("cases", len(out), tally)
    return out


def lean_label(c):
    if not c:
        return "(∅ : Finset (Fin 6))"
    return "{" + ", ".join(str(a) for a in c) + "}"


def index_kind(k, classes, index, n):
    """Translate a label-based kind into index-based Lean source."""
    t = k[0]
    idx = lambda c: index[c]  # noqa: E731
    fins = lambda T: "{" + ", ".join(str(x) for x in sorted(T)) + "}"  # noqa: E731
    flist = lambda T: "[" + ", ".join(str(x) for x in sorted(T)) + "]"  # noqa: E731
    if t == "total":
        return ".total"
    if t == "cap":
        return f".cap {idx(k[1])}"
    if t == "paircap":
        return f".paircap {idx(k[1])} {idx(k[2])}"
    if t == "floor":
        K = k[1]
        T = [i for i, c in enumerate(labels_list(classes)) if set(c) <= set(K)]
        return f".floor {label_finset(K)} {flist(T)}"
    if t == "contact":
        return f".contact {idx(())} {idx((k[1],))}"
    if t == "pair":
        a, b = k[1], k[2]
        d = f"some {idx((a, b))}" if (a, b) in classes else "none"
        return f".pair {idx((a,))} {idx((b,))} ({d} : Option (Fin {n}))"
    if t == "nosilent":
        a, b = k[1], k[2]
        return f".nosilent {idx(())} {idx((a, b))} {idx((a,))} {idx((b,))}"
    if t == "sees":
        c, i = k[1], k[2]
        R = [x for x, lab in enumerate(labels_list(classes)) if i in lab]
        return f".sees {idx(c)} {i} {flist(R)}"
    if t == "hit":
        a, b = k[1], k[2]
        return f".hit {idx(())} {idx((a, b))}"
    if t in ("silent", "impossiblesilent"):
        a, b = k[1], k[2]
        T = [x for x, lab in enumerate(labels_list(classes)) if set(lab) <= {a, b}]
        return f".{'silent' if t == 'silent' else 'impossibleSilent'} {idx(())} {idx((a, b))} {flist(T)}"
    if t == "impossiblefloor":
        K = k[1]
        T = [i for i, c in enumerate(labels_list(classes)) if set(c) <= set(K)]
        return f".impossibleFloor {label_finset(K)} {flist(T)}"
    if t in ("le", "ge"):
        return f".{t} {idx(k[1])} {idx(k[2])} {k[3]}"
    raise ValueError(k)


def labels_list(classes):
    labels = [()] + [(a,) for a in range(6)]
    for lab in classes:
        if len(lab) == 2 and lab not in labels:
            labels.append(lab)
    return labels


def label_finset(K):
    return "{" + ", ".join(str(a) for a in K) + "}" if K else "(∅ : Finset (Fin 6))"


def collect_leaves(t, path):
    """Return the leaves as (path innermost first, entries), and the tree shape."""
    if t[0] == "leaf":
        return [(path, t[1])]
    if t[0] == "alt":
        _, (a, b), hit, sil, quiet = t
        return collect_leaves(hit, path + [("hit", a, b)]) + collect_leaves(sil, path + [(quiet, a, b)])
    _, c, d, k, low, high = t
    return collect_leaves(low, path + [("le", c, d, k)]) + collect_leaves(high, path + [("ge", c, d, k)])


def lean_tree(t, ind, name, counter, classes, index, n):
    """Emit the tree with leaves replaced by named defs; `counter` numbers them."""
    pad = " " * ind
    if t[0] == "leaf":
        k = counter[0]
        counter[0] += 1
        return f"{pad}(.leaf {name}_leaf{k})"
    if t[0] == "alt":
        _, (a, b), hit, sil, _q = t
        T = [x for x, lab in enumerate(labels_list(classes)) if set(lab) <= {a, b}]
        fl = "[" + ", ".join(str(x) for x in T) + "]"
        return (f"{pad}(.alt {index[()]} {index[(a, b)]} ({fl} : List (Fin {n}))\n"
                f"{lean_tree(hit, ind + 2, name, counter, classes, index, n)}\n"
                f"{lean_tree(sil, ind + 2, name, counter, classes, index, n)}\n{pad})")
    _, c, d, k, low, high = t
    return (f"{pad}(.split {index[c]} {index[d]} {k}\n{lean_tree(low, ind + 2, name, counter, classes, index, n)}\n"
            f"{lean_tree(high, ind + 2, name, counter, classes, index, n)}\n{pad})")


def leaf_path_lit(path_k, labels, index, cgn, i, n):
    items = []
    for step in reversed(path_k):
        t = step[0]
        f = lambda x: f"({x} : Fin {cgn}.n)"  # noqa: E731
        if t in ("hit", "silent", "impossiblesilent"):
            a, b = step[1], step[2]
            if t == "hit":
                items.append(f".pos (.hit {f(index[()])} {f(index[(a, b)])})")
            else:
                T = [x for x, lab in enumerate(labels) if set(lab) <= {a, b}]
                items.append(f".pos (Tree.altRow {cgn} {f(index[()])} {f(index[(a, b)])} "
                             f"([{', '.join(str(x) for x in T)}] : List (Fin {cgn}.n)))")
        else:
            c, d, kk = step[1], step[2], step[3]
            items.append(f".pos (.{t} {f(index[c])} {f(index[d])} {kk})")
    return "[" + ", ".join(items) + "]"


def emit_config(out, i, path):
    doubles, tree = out[i]
    data = json.loads((CHECKS / "silent_classes.json").read_text())["excluded"][i]
    classes = {tuple(a): n for a, n in data["classes"]}
    labels = labels_list(classes)
    n = len(labels)
    index = {c: x for x, c in enumerate(labels)}
    assert len(set(labels)) == n and labels[0] == ()
    cgn = f"silentConfig{i:02d}"
    name = f"silentTree{i:02d}"
    sizes = [classes[()]] + [classes[(a,)] for a in range(6)] + [classes[c] for c in labels[7:]]
    leaves = collect_leaves(tree, [])
    counter = [0]
    unk = [(a, b) for a in range(n) for b in range(n) if not (set(labels[a]) & set(labels[b]))]
    flit = lambda p: f"(({p[0]} : Fin {cgn}.n), ({p[1]} : Fin {cgn}.n))"  # noqa: E731
    header = ["import MathProofs.Erdos151.RamseyClassRows", "", "open Erdos151", "", "namespace Erdos151", ""]
    # ---- data file: configuration, numerals, unknowns, leaf data ----
    lines = ["import MathProofs.Erdos151.RamseyClassRows", "",
             f"/-! Configuration {i} of the double labels at (6, 20, 36) with 132 edges.",
             "The labels are referred to by their positions in `labels`: the blank, the",
             "six singletons and the distinct double labels. This file holds the",
             "configuration, its unknowns and the rows of every leaf of its tree. -/", "",
             "open Erdos151", "", "namespace Erdos151", "",
             f"/-- The labels, the sizes of their classes and the ordered edge total of",
             f"configuration {i}. -/",
             f"def {cgn} : Config :=",
             "  ⟨[" + ", ".join(lean_label(c) for c in labels) + "],",
             "   [" + ", ".join(str(x) for x in sizes) + "], 264⟩",
             "",
             "/-- The numerals of the statements below refer to this order. -/",
             f"instance {cgn}_nz : NeZero {cgn}.n := ⟨by decide⟩",
             "",
             "/-- The unknowns: the pairs of positions with disjoint labels. -/",
             f"theorem {cgn}_unknowns : {cgn}.unknownList =",
             "    [" + ", ".join(flit(p) for p in unk) + "] := by",
             "  decide +kernel",
             ""]
    for k, (_, entries) in enumerate(leaves):
        lines.append(f"/-- The rows and integer multipliers of leaf {k} of configuration {i}. -/")
        lines.append(f"def {name}_leaf{k} : List (Row {n} × ℤ) :=")
        lines.append("  [")
        for chunk in range(0, len(entries), 3):
            piece = entries[chunk:chunk + 3]
            txt = ", ".join(f"(.{'neg' if neg else 'pos'} ({index_kind(kind, classes, index, n)}), {q})" for kind, neg, q in piece)
            lines.append("    " + txt + ("," if chunk + 3 < len(entries) else ""))
        lines.append("  ]")
        lines.append("")
    lines += [f"/-- The configuration lists the blank and the six singletons, lists no label",
              "twice, lists only the blank, singletons and labels of at least two marks, and",
              "gives a positive size to every class. -/",
              f"theorem {cgn}_plain : {cgn}.plain := by",
              "  decide +kernel",
              "",
              f"/-- The labels of the configuration are distinct. -/",
              f"theorem {cgn}_inj : Function.Injective {cgn}.lab := by",
              "  decide +kernel",
              ""]
    lines.append("end Erdos151")
    (path / f"RamseySilentTree{i:02d}d.lean").write_text("\n".join(lines) + "\n")
    # ---- part files: the kernel checks, in groups of leaves ----
    parts, cur, cur_size = [], [], 0
    for k, (_, entries) in enumerate(leaves):
        if cur and (len(cur) >= 4 or cur_size + len(entries) > 120):
            parts.append(cur)
            cur, cur_size = [], 0
        cur.append(k)
        cur_size += len(entries)
    if cur:
        parts.append(cur)
    CH = 32
    for pi, ks in enumerate(parts):
        lines = [f"import MathProofs.Erdos151.RamseySilentTree{i:02d}d", "",
                 f"/-! The kernel checks of leaves {', '.join(str(k) for k in ks)} of configuration {i},",
                 "piece by piece: the entries, the unknowns in chunks, and the remaining",
                 "conditions. -/", "", "open Erdos151", "", "namespace Erdos151", ""]
        for k in ks:
            path_k = leaves[k][0]
            path_lit = leaf_path_lit(path_k, labels, index, cgn, i, n)
            lines.append(f"/-- The entries of leaf {k} are well formed. -/")
            lines.append(f"theorem {name}_leaf{k}_ok : Leaf.okPart {cgn} {path_lit} {name}_leaf{k} = true := by")
            lines.append("  decide +kernel")
            lines.append("")
            chunks = [unk[c0:c0 + CH] for c0 in range(0, len(unk), CH)]
            for j, ch in enumerate(chunks):
                lines.append(f"/-- The multipliers of leaf {k} give nonpositive combined coefficients on chunk {j}. -/")
                lines.append(f"theorem {name}_leaf{k}_chunk{j} :")
                lines.append(f"    Leaf.unkPart {cgn} {name}_leaf{k} [" + ", ".join(flit(p) for p in ch) + "] = true := by")
                lines.append("  decide +kernel")
                lines.append("")
            lines.append(f"/-- The multipliers of leaf {k} are nonnegative and its combined bound is positive. -/")
            lines.append(f"theorem {name}_leaf{k}_rest : Leaf.restPart {cgn} {name}_leaf{k} = true := by")
            lines.append("  decide +kernel")
            lines.append("")
            chunk_lists = ", ".join("[" + ", ".join(flit(p) for p in ch) + "]" for ch in chunks)
            lines.append(f"/-- The kernel has checked every certificate of leaf {k}. -/")
            lines.append(f"theorem {name}_leaf{k}_checked :")
            lines.append(f"    Leaf.check {cgn} {path_lit} {name}_leaf{k} = true := by")
            lines.append(f"  refine Leaf.check_of (ok := {name}_leaf{k}) (chunks := [{chunk_lists}]) {name}_leaf{k}_ok rfl ?_ ?_ {name}_leaf{k}_rest")
            lines.append(f"  · rw [{cgn}_unknowns]")
            lines.append("    decide")
            lines.append("  · intro c hc")
            for j in range(len(chunks)):
                if j < len(chunks) - 1:
                    lines.append("    rcases List.mem_cons.mp hc with rfl | hc")
                    lines.append(f"    · exact {name}_leaf{k}_chunk{j}")
                else:
                    lines.append("    rcases List.mem_singleton.mp hc with rfl")
                    lines.append(f"    exact {name}_leaf{k}_chunk{j}")
            lines.append("")
        lines.append("end Erdos151")
        (path / f"RamseySilentTree{i:02d}p{pi}.lean").write_text("\n".join(lines) + "\n")
    # ---- the tree file ----
    lines = [f"import MathProofs.Erdos151.RamseySilentTree{i:02d}d"] + [f"import MathProofs.Erdos151.RamseySilentTree{i:02d}p{pi}" for pi in range(len(parts))] + ["",
             f"/-! The tree of cases of configuration {i}, assembled from its checked leaves. -/", "",
             "namespace Erdos151", "",
             f"/-- The tree of cases of configuration {i}. -/",
             f"def {name} : Tree {n} :=",
             lean_tree(tree, 2, name, counter, classes, index, n),
             "",
             f"/-- Every alternative names the blank and a double of configuration {i}. -/",
             f"theorem {name}_well : {name}.wellFormed {cgn} = true := by",
             "  decide +kernel",
             "",
             "set_option linter.unusedSimpArgs false in",
             f"/-- Every leaf of the tree of configuration {i} is checked. The unused",
             "argument linter is off: whether `simp` uses `List.mem_singleton` here",
             "varies between runs. -/",
             f"theorem {name}_leaves :",
             f"    ∀ l ∈ Tree.leaves {cgn} [] {name}, Leaf.check {cgn} l.1 l.2 = true := by",
             "  intro l hl"]
    # The disjunction keeps the shape of the tree, so no reassociation is needed.
    def rcpat(t):
        if t[0] == "leaf":
            return "hl"
        i = 2 if t[0] == "alt" else 4
        return "(" + rcpat(t[i]) + " | " + rcpat(t[i + 1]) + ")"
    lines.append(f"  simp only [Tree.leaves, {name}, List.mem_append, List.mem_singleton] at hl")
    lines.append("  rcases hl with " + rcpat(tree))
    for k in range(len(leaves)):
        lines.append(f"  · subst hl; exact {name}_leaf{k}_checked")
    lines.append("")
    lines.append("end Erdos151")
    (path / f"RamseySilentTree{i:02d}.lean").write_text("\n".join(lines) + "\n")


def emit_index(out, path):
    n = len(out)
    lines = ["import MathProofs.Erdos151.RamseyClassRows"] + [f"import MathProofs.Erdos151.RamseySilentTree{i:02d}" for i in range(n)] + ["",
             "/-! The 21 configurations of double labels at (6, 20, 36) with 132 edges,",
             "each with its tree of cases. Every leaf of every tree is checked by the",
             "kernel, piece by piece, in the modules of its configuration. -/", "",
             "namespace Erdos151", "",
             "/-- The 21 representatives, in the order of the independent check. -/",
             "def silentConfigOf : Fin 21 → Config :=",
             "  ![" + ", ".join(f"silentConfig{i:02d}" for i in range(n)) + "]", "",
             "/-- Every tree is well formed and every leaf of every tree is checked. -/",
             "theorem silentTrees_checked (i : Fin 21) :",
             "    ∃ t : Tree (silentConfigOf i).n, t.wellFormed (silentConfigOf i) = true ∧",
             "      ∀ l ∈ Tree.leaves (silentConfigOf i) [] t, Leaf.check (silentConfigOf i) l.1 l.2 = true := by",
             "  fin_cases i"]
    for i in range(n):
        lines.append(f"  · exact ⟨silentTree{i:02d}, silentTree{i:02d}_well, silentTree{i:02d}_leaves⟩")
    lines += ["", "end Erdos151"]
    (path / "RamseySilentTrees.lean").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    out = main()
    dest = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "generated"
    dest.mkdir(exist_ok=True)
    for i in range(len(out)):
        emit_config(out, i, dest)
    emit_index(out, dest)
    print("written", len(out) + 1, "files to", dest)
