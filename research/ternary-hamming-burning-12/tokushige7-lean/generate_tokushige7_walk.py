#!/usr/bin/env python3
"""Generate the k = 7 walk modules for Tokushige's problem (Statement 7, n = 22).

`Tokushige7.statement7_iff_uncertified` reduces Statement 7 to the nine-type profiles in normal
form (`TokushigeSymmetry.NormalForm`: n0 is a largest entry, and (n1, n3, n4, n5) is
lexicographically at least (n2, n6, n8, n7)) that are not certified (`Tokushige7.Certified7`):
neither the profile's own shape is accepted nor some coalescing of its types into blocks has an
accepted block shape and keeps the first three centres in their bands.

`nfcert.cpp` walks the 379,559 normal-form profiles in lexicographic order and, for each, finds
the identity certificate (accepted shape), else a coalescing certificate (blocks and phases),
else reports it residual. Its output `nfcerts.tsv` has one line per profile:

    n0,...,n8 <TAB> idx <TAB> mask:phase|mask:phase|...     (certified; one entry per block)
    n0,...,n8 <TAB> RES                                      (residual)

This script turns it into Lean data. `Tokushige7Walk.segR` repeats the walk in the kernel for
one prefix (n0, n1, n2) and a range of n3, reading one code per normal-form profile:

    0                                               residual: the profile is stored in
                                                    `residualT` under its key (`key9`)
    1 + idx                                         identity: accepted shape of index idx
    1 + idx + 512 * (1 + PH + 3^9 * (G + 2^9 * LB))  coalescing: labels LB (base 9), merged
                                                    labels G (bit mask), phases PH (base 3)

A merged block is labelled by its smallest type; a type in no merged block keeps its own label.

Generated modules (in `Mathproofs/Combinatorics/`):

* `TernaryTokushige7WalkData`: two balanced search trees (`Tokushige7Walk.ST`): `shapeT`, the
  accepted shapes keyed by their index in `accepted_order.txt` (which is `acceptedShapes7`), and
  `residualT`, the residual profiles keyed by `key9` (the profile as a number in base 32, n0 the
  most significant digit); `residual7 := residualT.vals` lists them in lexicographic order. A
  lookup visits one node per level. A linear scan of the residual list would nest the kernel's
  reduction once per entry and run out of stack ("deep recursion detected"). Each tree is cut
  into literals of at most SUB entries (`shapeT_0`, …, `residualT_0`, …) under a small skeleton.
* `TernaryTokushige7Segs{01,...}`: per prefix, the codes, `segR ... = some []` by kernel
  evaluation for each range of n3, and `PrefixGood residual7 n0 n1 n2`. A range holds at most
  CHUNK normal-form profiles, unless a single value of n3 has more (the largest has 2,030),
  since a kernel evaluation's memory grows with its length.
* `TernaryTokushige7SegsAll`: `enumPre` is the concatenation of the modules' prefix lists, and
  `allPrefixGood : AllPre residual7 enumPre`.

The script only produces data and chooses how the walk is cut into pieces. Lean checks every
piece; wrong data makes the build fail, it cannot make it prove anything false.

Usage: generate_tokushige7_walk.py order <lean-root-dir>
           writes accepted_order.txt (the shapes of `acceptedShapes7`, in order) for nfcert
       generate_tokushige7_walk.py lean <lean-root-dir> <nfcerts.tsv>
           writes the Lean modules
"""
import os
import re
import sys

sys.set_int_max_str_digits(0)

HERE = os.path.dirname(os.path.abspath(__file__))
CHUNK = 2000          # normal-form profiles per kernel evaluation
MODULE = 10000        # normal-form profiles per module (prefixes are never split across modules)
LIST = 1000           # entries per list literal
SUB = 255             # entries per search-tree literal (8 levels; the elaborator's recursion grows
                      # with the nesting depth, and a 12-level literal exceeded its limit)
GEN = "research/ternary-hamming-burning-12/tokushige7-lean/generate_tokushige7_walk.py"


def accepted_shapes(lean_root):
    path = os.path.join(lean_root, "Mathproofs", "Combinatorics", "TernaryTokushige7Accepted.lean")
    text = open(path).read()
    start = text.index("def acceptedShapes7 : List (List Nat) :=")
    end = text.index("]]", start) + 2
    body = text[start:end].split(":=", 1)[1]
    return [list(map(int, m.split(","))) for m in re.findall(r"\[([0-9, ]+)\]", body)]


def enum_pre():
    """The prefixes of `Tokushige7Walk.enumPre`, in its order."""
    return [(n0, n1, n2) for n0 in range(23) for n1 in range(n0 + 1) for n2 in range(n1 + 1)
            if 3 <= n0 and n0 + n1 + n2 <= 22 and 22 - n0 - n1 - n2 <= 6 * n0]


def code_of(rest):
    if rest == "RES":
        return 0
    idx, blocks = rest.split("\t")
    idx = int(idx)
    assert idx < 512
    bl = [tuple(map(int, b.split(":"))) for b in blocks.split("|")]
    if all(bin(m).count("1") == 1 for m, _ in bl):
        return 1 + idx
    beta, ph, g = list(range(9)), [0] * 9, 0
    for mask, phase in bl:
        mem = [t for t in range(9) if mask >> t & 1]
        lead = mem[0]
        ph[lead] = phase
        if len(mem) > 1:
            g |= 1 << lead
            for t in mem:
                beta[t] = lead
    assert all(beta[t] == t or (g >> beta[t]) & 1 for t in range(9))
    lb = sum(beta[t] * 9 ** t for t in range(9))
    phs = sum(ph[b] * 3 ** b for b in range(9))
    return 1 + idx + 512 * (1 + phs + 19683 * (g + 512 * lb))


def in_bounds(p):
    """Every entry is at most n0, as in the loops of `segR`."""
    return all(x <= p[0] for x in p)


def wrap(items, ind, width=100):
    """Comma-separated items, wrapped at `width` with `ind` spaces of indentation."""
    lines, cur = [], ""
    for it in items:
        s = it + ", "
        if cur and ind + len(cur) + len(s) > width:
            lines.append(cur.rstrip())
            cur = ""
        cur += s
    lines.append(cur.rstrip().rstrip(","))
    return ("\n" + " " * ind).join(lines)


def lean_list(name, xs, fmt=str, width=100):
    lines, cur = [], ""
    for x in xs:
        s = fmt(x) + ", "
        if len(cur) + len(s) > width:
            lines.append(cur.rstrip())
            cur = ""
        cur += s
    if cur:
        lines.append(cur.rstrip())
    if not lines:
        return f"def {name} : List Nat := []\n"
    body = "\n  ".join(lines)
    return f"def {name} : List Nat :=\n  [{body.rstrip(',')}]\n"


def key9(p):
    """`Tokushige7Walk.key9`: the profile as a number in base 32, n0 the most significant digit."""
    k = 0
    for x in p:
        k = 32 * k + x
    return k


def tree(items, lo, hi, ind, name=None, subs=None):
    """A balanced `ST` literal of items[lo:hi], a list of (key, list) sorted by key. With `subs`,
    every subtree of at most SUB entries is appended to `subs` and referenced as `{name}_{i}`."""
    if lo >= hi:
        return ".leaf"
    if subs is not None and hi - lo <= SUB:
        subs.append(tree(items, lo, hi, 2))
        return f"{name}_{len(subs) - 1}"
    mid = (lo + hi) // 2
    k, v = items[mid]
    if hi - lo == 1:
        return f"(.node .leaf {k} {v} .leaf)"
    pad = " " * (ind + 2)
    return (f"(.node\n{pad}{tree(items, lo, mid, ind + 2, name, subs)}\n{pad}{k} {v}\n"
            f"{pad}{tree(items, mid + 1, hi, ind + 2, name, subs)})")


def tree_defs(name, doc, items):
    """The definition `name : ST`, a balanced search tree of items (a list of (key, list) sorted
    by key). Its subtrees of at most SUB entries are the definitions `{name}_0`, `{name}_1`, …,
    in key order, so that no literal nests more than 8 levels."""
    subs = []
    top = tree(items, 0, len(items), 2, name, subs) if len(items) > SUB else tree(items, 0, len(items), 2)
    out = "".join(f"def {name}_{i} : ST :=\n  {t}\n\n" for i, t in enumerate(subs))
    return out + f"/-- {doc} -/\ndef {name} : ST :=\n  {top}\n\n"


def header(imports, title, doc):
    imp = "".join(f"import Mathproofs.Combinatorics.{m}\n" for m in imports)
    return f"{imp}\n/-!\n# {title}\n\n{doc}\n\nGenerated by `{GEN}`; do not edit.\n-/\n\n"


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "order":
        shapes = accepted_shapes(sys.argv[2])
        with open(os.path.join(HERE, "accepted_order.txt"), "w") as f:
            for s in shapes:
                f.write(",".join(map(str, s)) + "\n")
        print(f"{len(shapes)} accepted shapes")
        return
    if len(sys.argv) != 4 or sys.argv[1] != "lean":
        sys.exit(__doc__)
    lean_root, tsv = sys.argv[2], sys.argv[3]
    shapes = accepted_shapes(lean_root)
    out_dir = os.path.join(lean_root, "Mathproofs", "Combinatorics")

    prefixes = {}            # prefix -> list of (n3, code), in walk order
    residual = []
    prev = None
    for line in open(tsv):
        prof, rest = line.rstrip("\n").split("\t", 1)
        p = tuple(map(int, prof.split(",")))
        assert prev is None or prev < p, "nfcerts.tsv is not in lexicographic order"
        prev = p
        assert sum(p) == 22 and in_bounds(p)
        code = code_of(rest)
        if code == 0:
            residual.append(list(p))
        prefixes.setdefault(p[:3], []).append((p[3], code))
    pre = enum_pre()
    assert set(prefixes) == set(pre), "the prefixes differ from enumPre"
    total = sum(len(v) for v in prefixes.values())
    ident = sum(1 for v in prefixes.values() for _, c in v if 0 < c < 513)
    print(f"{total} normal-form profiles: {ident} identity, {total - ident - len(residual)} "
          f"coalesced, {len(residual)} residual; {len(pre)} prefixes")

    # chunks: contiguous ranges of n3 covering 0..min(r, n0)
    chunks = {}
    for p in pre:
        n0, r = p[0], 22 - sum(p)
        top = min(r, n0)
        per = [[] for _ in range(top + 1)]
        for n3, c in prefixes[p]:
            per[n3].append(c)
        cs, lo, cur = [], 0, []
        for n3 in range(top + 1):
            if cur and len(cur) + len(per[n3]) > CHUNK:
                cs.append((lo, n3 - lo, cur))
                lo, cur = n3, []
            cur = cur + per[n3]
        cs.append((lo, top + 1 - lo, cur))
        chunks[p] = cs

    # modules: consecutive prefixes, about MODULE profiles each
    modules, cur, size = [], [], 0
    for p in pre:
        cur.append(p)
        size += len(prefixes[p])
        if size >= MODULE:
            modules.append(cur)
            cur, size = [], 0
    if cur:
        modules.append(cur)

    # WalkData
    data = header(["TernaryTokushige7Walk"], "k = 7 walk data: the shape tree and the residual profiles",
                  f"`shapeT` stores the {len(shapes)} accepted shapes under their index in "
                  f"`acceptedShapes7`.\n`residualT` stores the {len(residual)} normal-form profiles "
                  "that have no certificate under their key\n`key9`, and `residual7` lists them in "
                  "lexicographic order.")
    data += "namespace Tokushige7Walk\nopen Tokushige7\n\n"
    data += tree_defs("shapeT", "The accepted shapes, by index.", list(enumerate(shapes)))
    data += ("theorem shapeT_vals : ∀ v ∈ shapeT.vals, v ∈ acceptedShapes7 := by decide +kernel\n\n")
    items = [(key9(r), r) for r in residual]
    assert all(a[0] < b[0] for a, b in zip(items, items[1:])), "residual keys are not increasing"
    data += tree_defs("residualT", "The normal-form profiles with no certificate, by key.", items)
    data += ("/-- The normal-form profiles with no certificate. -/\n"
             "def residual7 : List (List Nat) := residualT.vals\n\n")
    data += f"theorem residual7_length : residual7.length = {len(residual)} := by decide +kernel\n\n"
    data += "end Tokushige7Walk\n"
    with open(os.path.join(out_dir, "TernaryTokushige7WalkData.lean"), "w") as f:
        f.write(data)

    names = []
    for mi, mod in enumerate(modules, 1):
        name = f"TernaryTokushige7Segs{mi:02d}"
        names.append(name)
        nprof = sum(len(prefixes[p]) for p in mod)
        s = header(["TernaryTokushige7WalkData"], f"k = 7 walk, part {mi:02d}",
                   f"{len(mod)} prefixes from {mod[0]} to {mod[-1]}, {nprof} normal-form profiles. "
                   "For each range of `n₃`,\n`segR` reads one code per normal-form profile; "
                   "the walk succeeds by kernel evaluation.")
        s += "namespace Tokushige7Walk\n\n"
        for p in mod:
            tag = "_".join(map(str, p))
            r = 22 - sum(p)
            segs = []
            for ci, (lo, cnt, codes) in enumerate(chunks[p]):
                cname = f"c_{tag}_{ci}"
                parts = [codes[i:i + LIST] for i in range(0, len(codes), LIST)] or [[]]
                if len(parts) == 1:
                    s += lean_list(cname, parts[0])
                else:
                    for pi, part in enumerate(parts):
                        s += lean_list(f"{cname}_{pi}", part)
                    s += f"def {cname} : List Nat := " + " ++ ".join(
                        f"{cname}_{pi}" for pi in range(len(parts))) + "\n"
                sname = f"s_{tag}_{ci}"
                s += (f"\n/-- {len(codes)} normal-form profile{'' if len(codes) == 1 else 's'}, "
                      f"`{lo} ≤ n₃ < {lo + cnt}`. -/\n"
                      f"theorem {sname} : SegGood residual7 {p[0]} {p[1]} {p[2]} {lo} {cnt} :=\n"
                      f"  segGood_of shapeT_vals (by decide) (by decide) (by decide)\n"
                      f"    (by decide +kernel : segR shapeT residualT {p[0]} {p[1]} {p[2]} {r} {lo} {cnt} "
                      f"{cname} = some [])\n\n")
                segs.append(sname)
            # explicit counts: the elaborator must not match `a + b` against `min r n0 + 1`
            lines, prev, acc = [], segs[0], chunks[p][0][1]
            for i, (sn, (_, cnt, _)) in enumerate(zip(segs[1:], chunks[p][1:]), 1):
                join = f"segGood_join (a := {acc}) (b := {cnt}) {prev} {sn}"
                acc += cnt
                if i < len(segs) - 1:
                    lines.append(f"have h{i} := {join}")
                    prev = f"h{i}"
                else:
                    lines.append(join)
            if not lines:
                lines = [segs[0]]
            s += (f"theorem p_{tag} : PrefixGood residual7 {p[0]} {p[1]} {p[2]} :=\n  "
                  + "\n  ".join(lines) + "\n\n")
        s += (f"/-- The prefixes of this part. -/\ndef pre{mi:02d} : List (Nat × Nat × Nat) :=\n  ["
              + wrap([f"({a}, {b}, {c})" for a, b, c in mod], 3) + "]\n\n")
        s += (f"theorem all{mi:02d} : AllPre residual7 pre{mi:02d} :=\n  ⟨"
              + wrap([f"p_{'_'.join(map(str, p))}" for p in mod] + ["trivial"], 3) + "⟩\n\n")
        s += "end Tokushige7Walk\n"
        with open(os.path.join(out_dir, name + ".lean"), "w") as f:
            f.write(s)

    alls = header(names, "k = 7 walk: every prefix",
                  f"`enumPre` is the concatenation of the prefix lists of the {len(names)} parts, so "
                  "every prefix of a\nnormal-form profile is good (`allPrefixGood`).")
    alls += "namespace Tokushige7Walk\n\n"
    pres = [f"pre{i:02d} ++" for i in range(1, len(names))] + [f"pre{len(names):02d}"]
    alls += ("theorem enumPre_eq : enumPre =\n    " + wrap(pres, 4).replace("++,", "++")
             + " := by\n  decide +kernel\n\n")
    # `++` associates to the left: peel the parts off the right
    alls += ("/-- Every prefix of a normal-form profile is good. -/\n"
             "theorem allPrefixGood : AllPre residual7 enumPre := by\n  rw [enumPre_eq]\n")
    for i in range(len(names), 1, -1):
        alls += f"  refine allPre_append ?_ all{i:02d}\n"
    alls += "  exact all01\n\n"
    alls += "end Tokushige7Walk\n"
    with open(os.path.join(out_dir, "TernaryTokushige7SegsAll.lean"), "w") as f:
        f.write(alls)
    nchunks = sum(len(v) for v in chunks.values())
    print(f"{len(names)} modules, {nchunks} kernel evaluations "
          f"(largest {max(len(c[2]) for v in chunks.values() for c in v)} profiles)")


if __name__ == "__main__":
    main()
