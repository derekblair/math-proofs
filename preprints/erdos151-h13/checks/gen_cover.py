"""The passage from a labeling to a representative with at most 131 edges, as Lean modules.

Input: base_refutations.json of this directory, the 4497 classes of renamings of the
count triples (8, 16, 36), (8, 17, 36) and (7, 19, 36), in the order of the file.  With
36 incidences every row has six entries, so the sizes of the private groups and the
label of three marks, if there is one, fix the degrees of the multigraph of the pairs.
For every vector of private groups that does not increase, and every label of three
marks, this program enumerates the multigraphs with these degrees in the order of
`Cnt.enum` and finds for each a representative of the file and a renaming of the marks
that carries the representative to it.  A module holds, for one vector of private
groups, the keys of its representatives, refuted by their leaves at every edge total of
at most 131 since no leaf uses the lower total, and for every label of
three marks the list of profiles and the list of matches; the kernel repeats the
enumeration and checks every match.  The last module lists the vectors.

usage: python3 -IB gen_cover.py [empty directory]
"""
import itertools
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
TRIPLES = [(8, 16, 36), (8, 17, 36), (7, 19, 36)]
TOTAL = 262
PER = 20
STATES = 6000
MARKS = range(6)
PAIRS = [(a, b) for a in MARKS for b in range(a + 1, 6)]
PERMS = list(itertools.permutations(MARKS))


def mask(c):
    return sum(1 << a for a in c)


def left(i):
    """The numbers of pairs from position i on at the six marks, packed in base sixteen."""
    return sum(16 ** a * sum(1 for p in PAIRS[i:] if a in p) for a in MARKS)


LEFT = [left(i) for i in range(16)]


def enumerate_pairs(degrees):
    """The multiplicities of the fifteen pairs with the given degrees, in the order of `Cnt.enum`."""
    out = []

    def go(i, rem, acc):
        if any(rem[a] > 6 * (LEFT[i] >> 4 * a & 15) for a in MARKS):
            return
        if i == 15:
            out.append(tuple(acc))
            return
        a, b = PAIRS[i]
        for m in range(min(rem[a], rem[b]) + 1):
            r = list(rem)
            r[a] -= m
            r[b] -= m
            go(i + 1, r, acc + [m])

    go(0, list(degrees), [])
    return out


def states(degrees, i):
    """The number of states that `Cnt.enum` visits from the pair at position i on."""
    n = 1
    if i < 15 and all(degrees[a] <= 6 * (LEFT[i] >> 4 * a & 15) for a in MARKS):
        a, b = PAIRS[i]
        for m in range(min(degrees[a], degrees[b]) + 1):
            rest = list(degrees)
            rest[a] -= m
            rest[b] -= m
            n += states(rest, i + 1)
    return n


def pieces(out, n, d, rem, i, done, acc, keys):
    """Append the lists of profiles and the checks of an enumeration, cut below the multiplicities
    of its first pair while it visits more than `STATES` states.  `keys` maps the number of a
    piece to its profiles."""
    cs = "[" + ", ".join(map(str, LEFT[i:])) + "]"
    ps = f"(Multi.pairs.drop {i})" if i else "Multi.pairs"
    goal = f"Cnt.enum {d} {ps} {done}\n    {cs}\n    {hex(acc)} {n}_keys = true"
    if states(rem, i) <= STATES:
        out.append(f"/-- The profiles with {i} multiplicities fixed, in the order of the enumeration. -/")
        out.append(f"def {n}_keys : List ℕ :=\n  [ {nats([hex(x) for x in keys], 120)} ]\n")
        out.append(f"theorem {n}_enum : {goal} := by\n  decide +kernel\n")
        return
    a, b = PAIRS[i]
    top = min(rem[a], rem[b])
    for m in range(top + 1):
        rest = list(rem)
        rest[a] -= m
        rest[b] -= m
        pieces(out, f"{n}{'abcdefg'[m]}", d, rest, i + 1, done + m * (16 ** a + 16 ** b),
               acc + m * 256 ** mask((a, b)), [x for x in keys if x >> 8 * mask((a, b)) & 255 == m])
    parts = [f"{n}{'abcdefg'[m]}" for m in range(top + 1)]
    os = "[" + ", ".join(f"{q}_keys" for q in parts) + "]"
    out.append(f"/-- The profiles of the pieces below the pair ({a}, {b}). -/")
    out.append(f"def {n}_keys : List ℕ := List.flatten {os}\n")
    out.append(f"theorem {n}_enum : {goal} := by")
    out.append(f"  refine Cnt.enum_split (p := ({a}, {b})) (ps := Multi.pairs.drop {i + 1}) {os} rfl ?_")
    out.append("  intro m hc _")
    out.append(f"  have hk : Cnt.cap {d} {done} ({a}, {b}) = {top} := by decide +kernel")
    out.append("  rw [hk] at hc")
    out.append("  have hm : " + " ∨ ".join(f"m = {m}" for m in range(top + 1)) + " := by omega")
    out.append("  rcases hm with " + " | ".join(["rfl"] * (top + 1)))
    out += [f"  · exact {q}_enum" for q in parts]
    out.append("")


def packed(entries):
    return sum(s * 256 ** m for m, s in entries.items())


def sparse(t, groups, labels):
    """The masks of the labels with the sizes of their classes, in the order of the Lean configuration."""
    out = {0: t}
    for a in MARKS:
        if groups[a]:
            out[1 << a] = groups[a]
    for c in sorted(set(map(tuple, labels)), key=lambda c: (len(c), c)):
        out[mask(c)] = sum(1 for d in labels if tuple(d) == c)
    return out


def rename(m, s):
    return sum(1 << s[a] for a in MARKS if m >> a & 1)


def code(s):
    return sum(s[a] * 8 ** a for a in MARKS)


def sorted_vectors(p):
    """The vectors of six private groups of at most four vertices that do not increase, in the order of `Vec.sorted`."""
    return [v for v in itertools.product(range(5), repeat=6)
            if sum(v) == p and list(v) == sorted(v, reverse=True)]


def nats(xs, width=100):
    lines, cur = [], ""
    for x in xs:
        if len(cur) + len(x) + 2 > width and cur:
            lines.append(cur.rstrip())
            cur = ""
        cur += x + ", "
    lines.append(cur.rstrip().rstrip(","))
    return "\n    ".join(lines)


def module(k, j, v, reps, *, cases=None, counts=None, suffix="", conditional=False):
    """The module of the vector `v` of the triple number `k`; `reps` are its representatives by their numbers."""
    t, p, s = counts or TRIPLES[k]
    triples = [()] if s - p == 2 * (34 - t - p) else list(itertools.combinations(MARKS, 3))
    name = f"cover{k}_{j:02d}{suffix}"
    entries = [sparse(t, v, labels) for _, labels, _ in reps]
    where = {}
    for x, e in enumerate(entries):
        for f in PERMS:
            if all(v[f[a]] == v[a] for a in MARKS):
                where.setdefault(packed({rename(m, f): c for m, c in e.items()}), (x, code(f)))
    first, last = reps[0][0], reps[-1][0]
    param = " (hcase : Cnt.ContactCases)" if conditional else ""
    arg = " hcase" if conditional else ""
    vec = "[" + ", ".join(map(str, v)) + "]"
    out = ["import MathProofs.Erdos151.RamseyCountMatch"]
    if conditional:
        out.append("import MathProofs.Erdos151.RamseySevenPending")
        description = "The contact cases are hypotheses. The other representatives refute their keys."
    else:
        assert [i for i, _, _ in reps] == list(range(first, last + 1))
        description = f"Representatives {first} to {last} of the triple refute their keys."
    modules = sorted({i // PER for i, _, tree in reps if "contacts" not in tree})
    out += [f"import MathProofs.Erdos151.RamseyBase131T{k}M{i:03d}" for i in modules]
    out.append(f"""
/-! The labelings with the counts {counts or TRIPLES[k]} and at most 131 edges whose private groups have the sizes
{', '.join(map(str, v))}. {description} For
{'the specified large labels and rows' if cases is not None else 'the profiles without a label of three marks' if triples == [()] else 'every label of three marks'}, the kernel enumerates the multigraphs of the pairs
with the degrees that the rows leave, and checks for each a representative and a renaming of the
marks. Generated by `gen_cover.py`. -/
namespace Erdos151
""")
    blocks = []
    for lo in range(0, len(reps), PER):
        part = list(range(lo, min(lo + PER, len(reps))))
        b = f"{name}_reps{lo // PER:02d}"
        blocks.append(b)
        rows = ",\n    ".join("[" + ", ".join(f"({m}, {c})" for m, c in entries[x].items()) + "]" for x in part)
        label = "in this block" if conditional else f"{first + part[0]} to {first + part[-1]}"
        out.append(f"/-- The masks and sizes of representatives {label}. -/")
        out.append(f"def {b} : List (List (ℕ × ℕ)) :=\n  [ {rows} ]\n")
        binder = param if any("contacts" in reps[x][2] for x in part) else param.replace("hcase", "_hcase")
        out.append(f"theorem {b}_dead{binder} : ∀ S ∈ {b}, Cnt.Dead {TOTAL} S := by")
        out.append("  intro S h")
        for x in part:
            e, r = entries[x], f"base{k}_{reps[x][0]:04d}"
            head = (f"Rep.dead_tree {r}_tree {r}_plainE {r}_well {r}_checked" if "double" in reps[x][2]
                    else f"Rep.dead {r}_plainE {r}_checked")
            term = (f"{head} (by decide +kernel) (ms := [{', '.join(map(str, e))}])\n      "
                    f"(ss := [{', '.join(map(str, e.values()))}]) (by decide +kernel) rfl rfl")
            if "contacts" in reps[x][2]:
                assert conditional
                term = f"hcase.case{reps[x][0]}"
            if x != part[-1]:
                out.append(f"  rcases List.mem_cons.mp h with rfl | h\n  · exact {term}")
            else:
                out.append(f"  rcases List.mem_singleton.mp h with rfl\n  exact {term}")
        out.append("")
    out.append("/-- The representatives with these private groups. -/")
    out.append(f"def {name}_reps : List (List (ℕ × ℕ)) :=\n  " + " ++ (".join(blocks) + ")" * (len(blocks) - 1) + "\n")
    out.append(f"theorem {name}_dead{param} : ∀ S ∈ {name}_reps, Cnt.Dead {TOTAL} S := by\n  intro S h")
    for b in blocks[:-1]:
        out.append(f"  rcases List.mem_append.mp h with h | h\n  · exact {b}_dead{arg} S h")
    out.append(f"  exact {blocks[-1]}_dead{arg} S h\n")
    count = 0
    standard = cases is None
    if standard:
        cases = [([6] * 6, [T] if T else []) for T in triples]
    for rows, large in cases:
        degrees = [rows[a] - v[a] - sum(a in T for T in large) for a in MARKS]
        assert min(degrees) >= 0
        fixed = {0: t, **{1 << a: v[a] for a in MARKS}}
        for T in large:
            fixed[mask(T)] = fixed.get(mask(T), 0) + 1
        keys = [packed({**fixed, **{mask(q): m for q, m in zip(PAIRS, ms)}}) for ms in enumerate_pairs(degrees)]
        count += len(keys)
        found = [where[x] for x in keys]
        masks = list(map(mask, large))
        suffix = f"{sum(masks):02d}" if standard else "_".join(map(str, [rows.index(7), *masks]))
        n = f"{name}_{suffix}"
        ts = str(masks)
        d = sum(x * 16 ** a for a, x in enumerate(degrees))
        pieces(out, n, d, degrees, 0, 0, packed(fixed), keys)
        out.append("/-- A representative and a renaming for each profile. -/")
        out.append(f"def {n}_maps : List (ℕ × ℕ) :=\n  [ {nats([f'({x}, {w})' for x, w in found])} ]\n")
        out.append(f"theorem {n}_match : Cnt.matchAll {name}_reps {n}_keys {n}_maps = true := by\n  decide +kernel\n")
        proof = f"({name}_dead hcase)" if conditional else f"{name}_dead"
        out.append(f"theorem {n}{param} : Cnt.Group {TOTAL} {t} {rows} {vec} {ts} :=\n"
                   f"  Cnt.Group.of {proof} _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
                   f"    {n}_enum {n}_match\n")
    if standard and triples != [()]:
        out.append("/-- Every label of three marks. -/")
        out.append(f"theorem {name} : ∀ T ∈ Prof.labs.drop 15, Cnt.Group {TOTAL} {t} [6, 6, 6, 6, 6, 6] {vec}\n"
                   "    [Finset.mask T] := by")
        out.append("  have h : ∀ b ∈ Prof.masks.drop 15, "
                   f"Cnt.Group {TOTAL} {t} [6, 6, 6, 6, 6, 6] {vec} [b] := by\n    intro b hb")
        out.append("    have e : Prof.masks.drop 15 = [" + ", ".join(str(mask(T)) for T in triples) + "] := by decide +kernel")
        out.append("    rw [e] at hb")
        for T in triples[:-1]:
            out.append(f"    rcases List.mem_cons.mp hb with rfl | hb\n    · exact {name}_{mask(T):02d}")
        out.append(f"    rcases List.mem_singleton.mp hb with rfl\n    exact {name}_{mask(triples[-1]):02d}")
        out.append("  intro T hT\n  refine h _ ?_\n  rw [Prof.masks_eq, ← List.map_drop]\n  exact List.mem_map_of_mem hT\n")
    out.append("end Erdos151")
    return "\n".join(out) + "\n", count


def main():
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parents[2] / "lean/MathProofs/Erdos151"
    only = sys.argv[2:]
    data = json.loads((HERE / "base_refutations.json").read_text())
    total = 0
    for k, triple in enumerate(TRIPLES):
        reps = list(enumerate(data[str(triple)]))
        vectors = sorted_vectors(triple[1])
        assert {tuple(g) for _, (g, _, _) in reps} == set(vectors)
        for j, v in enumerate(vectors):
            name = f"RamseyCover131T{k}V{j:02d}"
            if only and name not in only:
                continue
            text, count = module(k, j, v, [(i, labels, leaf) for i, (g, labels, leaf) in reps if tuple(g) == v])
            (target / f"{name}.lean").write_text(text)
            total += count
            print(name, v, count, len(text), flush=True)
    print("profiles", total)


if __name__ == "__main__":
    main()
