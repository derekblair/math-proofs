"""The data of the enumeration of the multigraphs of double labels with
degrees 2, 2, 3, 3, 3 and 3, and the Lean file that the kernel checks it in.

A multigraph is a symmetric function on the marks with zero diagonal. Lean
enumerates them in `Multi.enum` by the pairs of marks (a, b) with a < b in
lexicographic order: the multiplicity of the first pair runs from zero to
the smaller remaining degree of its two marks, and a state is dropped as
soon as a mark has fewer remaining pairs than a third of its remaining
degrees. The first five pairs, those of the mark 0, split the enumeration
into 21 pieces. This script repeats the recursion, checks the result
against the independent enumeration of silent_classes.py, and writes
RamseyDoubleCover.lean: for every piece its length, its encodings, and a
permutation of the marks and a representative configuration per
multigraph, with the kernel checks and the case analysis that joins the
pieces. The kernel re-checks everything.
"""
from itertools import permutations
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
CHECKS = (HERE if (HERE / "silent_classes.py").exists() else
          HERE.parents[1] / "worktrees/math-formalize11-179-opus/preprints/erdos151-h13/checks")
sys.path.insert(0, str(CHECKS))
from silent_classes import multigraphs, orbit  # noqa: E402

MARKS = range(6)
PAIRS = [(a, b) for a in MARKS for b in MARKS if a < b]
DEGREES = [2, 2, 3, 3, 3, 3]
SPLIT = 5


def feasible(pairs, left):
    """Lean's test: a mark needs a pair for every three of its remaining degrees."""
    at = [sum(1 for q in pairs if a in q) for a in MARKS]
    return all(left[a] <= 3 * at[a] for a in MARKS)


def bound(pairs, left):
    (a, b), = pairs[:1]
    return min(left[a], left[b]) + 1


def enum(pairs, left, g):
    """The multigraphs of the subtree, in the order of `Multi.enum`."""
    if not pairs:
        return [g] if not any(left) else []
    if not feasible(pairs, left):
        return []
    (a, b), rest = pairs[0], pairs[1:]
    out = []
    for m in range(bound(pairs, left)):
        l2 = list(left)
        l2[a] -= m
        l2[b] -= m
        out += enum(rest, l2, {**g, (a, b): m})
    return out


def encode(g):
    """Base four digits of the upper triangle, least significant first."""
    return sum(g.get(p, 0) * 4 ** i for i, p in enumerate(PAIRS))


def value(g, a, b):
    return 0 if a == b else g.get((min(a, b), max(a, b)), 0)


def config_mult(case, a, b):
    if a == b:
        return 0
    return dict((tuple(k), n) for k, n in case["classes"]).get(tuple(sorted((a, b))), 0)


def preserves(f):
    return {f[0], f[1]} == {0, 1} and len(set(f)) == 6


def pieces():
    """The 21 prefixes of the first five pairs, the bound of each pair on
    the way, and the multigraphs of each subtree, in the order of `Multi.enum`."""
    out = []
    bounds = {}

    def walk(k, left, g, prefix):
        if k == SPLIT:
            out.append((tuple(prefix), enum(PAIRS[SPLIT:], left, g)))
            return
        assert feasible(PAIRS[k:], left)
        b = bound(PAIRS[k:], left)
        bounds[prefix] = b
        a, c = PAIRS[k]
        for m in range(b):
            l2 = list(left)
            l2[a] -= m
            l2[c] -= m
            walk(k + 1, l2, {**g, (a, c): m}, prefix + (m,))

    walk(0, list(DEGREES), {}, ())
    return out, bounds


def main():
    data = json.loads((CHECKS / "silent_classes.json").read_text())["excluded"]
    reps = [{(min(p), max(p)): config_mult(c, *p) for p in PAIRS} for c in data]
    ps, bounds = pieces()
    allg = [g for _, gs in ps for g in gs]
    assert len(ps) == 21, len(ps)
    assert len(allg) == 352, len(allg)
    other = {encode({(min(a, b), max(a, b)): m for (a, b), m in g.items()}) for g in multigraphs(DEGREES)}
    assert other == {encode(g) for g in allg}
    enc = [encode(g) for g in allg]
    found = set()
    out = []
    for prefix, gs in ps:
        renames, index = [], []
        for g in gs:
            hit = None
            for f in permutations(MARKS):
                if not preserves(f):
                    continue
                for i, rep in enumerate(reps):
                    # Lean checks the multigraph at the permuted marks.
                    if all(value(g, f[a], f[b]) == value(rep, a, b) for a in MARKS for b in MARKS):
                        hit = (f, i)
                        break
                if hit:
                    break
            assert hit is not None
            f, i = hit
            doubles_i = {(min(k), max(k)): n for k, n in data[i]["classes"] if len(k) == 2}
            assert orbit({p: m for p, m in g.items() if m}) == orbit(doubles_i)
            renames.append(f)
            index.append(i)
            found.add(i)
        out.append((prefix, [encode(g) for g in gs], renames, index))
    assert found == set(range(21))
    return enc, out, bounds


def rows(items, fmt, per, indent="    "):
    blocks = []
    for c in range(0, len(items), per):
        blocks.append(indent + ", ".join(fmt(x) for x in items[c:c + per]) + ("," if c + per < len(items) else ""))
    if not blocks:
        return "  []"
    return "  [\n" + "\n".join(blocks) + "\n  ]"


def matrix(items, fmt, per):
    """A Lean vector literal, at most `per` items per line."""
    if not items:
        return "  ![]"
    blocks = []
    for c in range(0, len(items), per):
        blocks.append("    " + ", ".join(fmt(x) for x in items[c:c + per]) + ("," if c + per < len(items) else ""))
    return "  ![\n" + "\n".join(blocks) + "\n  ]"


func = lambda f: "![" + ", ".join(str(x) for x in f) + "]"  # noqa: E731


def name(prefix):
    return "".join(str(m) for m in prefix)


def state(prefix):
    """The remaining degrees after the prefix, as in the unfolded recursion."""
    s = "Multi.six"
    w = "(fun _ _ => 0)"
    for k, m in enumerate(prefix):
        s = f"(Multi.consume {s} (0, {k + 1}).1 (0, {k + 1}).2 {m})"
        w = f"Multi.set {w} (0, {k + 1}) {m}"
    return s, w


def master(bounds):
    """The case analysis over the five pairs of the mark 0."""
    L = ["/-- Every multigraph of the enumeration is carried to the multigraph of",
         "double labels of one of the 21 representatives. -/",
         "theorem Multi.covered_all {χ : Fin 6 → Fin 6 → ℕ} (hχ : χ ∈ Multi.all) :",
         "    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by",
         "  rw [Multi.all, Multi.pairs_eq5] at hχ"]

    def step(k, prefix, ind):
        s, _ = state(prefix)
        pair = f"(0, {k + 1})"
        b = bounds[prefix]
        L.append(f"{ind}rw [Multi.enum, ite_eq_left (by decide), show (Nat.min (Multi.get {s} {pair}.1) "
                 f"(Multi.get {s} {pair}.2) + 1) = {b} from rfl] at hχ")
        L.append(f"{ind}rw [Multi.mem_sumTo_iff] at hχ")
        L.append(f"{ind}obtain ⟨m, hm, hχ⟩ := hχ")
        L.append(f"{ind}dsimp only at hχ")
        L.append(f"{ind}interval_cases m")
        for m in range(b):
            L.append(f"{ind}·")
            rec(k + 1, prefix + (m,), ind + "  ")

    def rec(k, prefix, ind):
        if k == SPLIT:
            L.append(f"{ind}exact Multi.covered_{name(prefix)} χ hχ")
        else:
            step(k, prefix, ind)

    step(0, (), "  ")
    return "\n".join(L + ["", "end Erdos151", ""])


def piece_block(prefix, encs, renames, index):
    """The data and the kernel checks of one piece."""
    n = len(encs)
    nm = name(prefix)
    ms = "[" + ", ".join(str(m) for m in prefix) + "]"
    empty = n == 0
    proof_decide = " := fun j => Fin.elim0 j" if empty else " := by\n  decide +kernel"
    L = [f"/-- The permutations of the marks for the piece {list(prefix)}. -/",
         f"def Multi.renames_{nm} : Fin {n} → (Fin 6 → Fin 6) :=", matrix(renames, func, 3), "",
         f"/-- The representatives for the piece {list(prefix)}. -/",
         f"def Multi.reps_{nm} : Fin {n} → Fin 21 :=", matrix(index, str, 21), "",
         f"/-- The piece {list(prefix)} has {n} multigraphs. -/",
         f"theorem Multi.len_{nm} : (Multi.piece {ms}).length = {n} := by",
         "  decide +kernel", "",
         f"/-- The encodings of the piece {list(prefix)} are those of the independent check. -/",
         f"theorem Multi.enc_{nm} : (Multi.piece {ms}).map Multi.encode =",
         f"    {rows(encs, str, 13).strip()} := by",
         "  decide +kernel", "",
         f"/-- Every permutation of the piece {list(prefix)} is fit. -/",
         f"theorem Multi.ok_{nm} : ∀ j : Fin {n}, Multi.Good (Multi.renames_{nm} j)" + proof_decide, "",
         f"/-- The permutation carries the multigraph of the piece {list(prefix)} to the",
         "multigraph of double labels of its representative. -/",
         f"theorem Multi.cov_{nm} : ∀ j : Fin {n}, ∀ a b : Fin 6,",
         f"    (Multi.piece {ms}).get (Fin.cast Multi.len_{nm}.symm j) (Multi.renames_{nm} j a) (Multi.renames_{nm} j b) =",
         f"      Config.mult (silentConfigOf (Multi.reps_{nm} j)) a b" + proof_decide, "",
         f"/-- Every multigraph of the piece {list(prefix)} is carried to the multigraph of",
         "double labels of a representative. -/",
         f"theorem Multi.covered_{nm} : ∀ χ ∈ Multi.piece {ms},",
         "    ∃ f i, Multi.Good f ∧ ∀ a b : Fin 6, χ (f a) (f b) = Config.mult (silentConfigOf i) a b := by",
         "  intro χ hχ",
         "  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hχ",
         f"  rw [Multi.len_{nm}] at hj"]
    if empty:
        L.append("  exact absurd hj (Nat.not_lt_zero j)")
    else:
        L += [f"  refine ⟨Multi.renames_{nm} ⟨j, hj⟩, Multi.reps_{nm} ⟨j, hj⟩, Multi.ok_{nm} _, fun a b => ?_⟩",
              "  rw [← he]",
              f"  exact Multi.cov_{nm} ⟨j, hj⟩ a b"]
    return "\n".join(L + [""])


HEADER = ["import MathProofs.Erdos151.RamseyDoubleGraphs", "",
          "/-! The kernel checks of some pieces of the enumeration of the multigraphs",
          "of double labels over the five pairs of the mark 0. The generator",
          "`double_graphs.py` of the independent check writes this file. -/", "",
          "open Finset", "", "namespace Erdos151", ""]


def piece_files(out, per):
    """The piece files, `per` pieces each."""
    files = []
    groups = [out[i:i + per] for i in range(0, len(out), per)]
    for gi, group in enumerate(groups):
        text = "\n".join(HEADER) + "\n"
        for prefix, encs, renames, index in group:
            text += piece_block(prefix, encs, renames, index) + "\n"
        text += "end Erdos151\n"
        files.append((f"RamseyDoublePiece{chr(ord('A') + gi)}", text))
    return files


def cover_text(enc, out, bounds, files):
    imports = [f"import MathProofs.Erdos151.{nm}" for nm, _ in files]
    lines = imports + ["",
                       "/-! The kernel checks of the enumeration of the multigraphs of",
                       "double labels over the five pairs of the mark 0: the encodings,",
                       "the total, and the case analysis that joins the pieces. The",
                       "generator `double_graphs.py` of the independent check writes this",
                       "file and the piece files. -/", "",
                       "namespace Erdos151", "",
                       "/-- The encodings of the 352 multigraphs, in the order of the independent",
                       "check: the multiplicities of the pairs of marks in lexicographic order as",
                       "base four digits, least significant first. -/",
                       "def Multi.encodes : List ℕ :=", rows(enc, str, 13), ""]
    total = sum(len(e) for _, e, _, _ in out)
    pieces = [f"(Multi.piece [{', '.join(str(m) for m in p)}])" for p, _, _, _ in out]
    lens = [f"Multi.len_{name(p)}" for p, _, _, _ in out]
    encs = [f"Multi.enc_{name(p)}" for p, _, _, _ in out]
    lines += ["/-- The pieces have 352 multigraphs, as the independent check. The lengths",
              "are those checked in the piece files. -/",
              "theorem Multi.total_length : " + " + ".join(f"{q}.length" for q in pieces) +
              f" = {total} := by",
              "  rw [" + ", ".join(lens) + "]", "",
              "set_option maxRecDepth 8000 in",
              "/-- The encodings of the pieces, in order, are those of the independent check. The",
              "encodings are those checked in the piece files. -/",
              "theorem Multi.all_encodes : " +
              "\n      ++ ".join(f"{q}.map Multi.encode" for q in pieces) +
              " =\n      Multi.encodes := by",
              "  rw [" + ", ".join(encs) + "]",
              "  decide", ""]
    lines += [master(bounds)]
    return "\n".join(lines)


def lean(dest, enc, out, bounds):
    dest = Path(dest)
    files = piece_files(out, 3)
    for nm, text in files:
        (dest.parent / f"{nm}.lean").write_text(text)
    dest.write_text(cover_text(enc, out, bounds, files))
    return [nm for nm, _ in files]


if __name__ == "__main__":
    enc, out, bounds = main()
    print("multigraphs", sum(len(e) for _, e, _, _ in out), "pieces", len(out),
          "max piece", max(len(e) for _, e, _, _ in out), "representatives used",
          len({i for _, _, _, idx in out for i in idx}))
    if len(sys.argv) > 1:
        names = lean(sys.argv[1], enc, out, bounds)
        print("written", sys.argv[1], "and", " ".join(names))
