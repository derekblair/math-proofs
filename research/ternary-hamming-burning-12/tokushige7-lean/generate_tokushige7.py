#!/usr/bin/env python3
"""Generate the k = 7 certificate modules for Tokushige's problem (Statement 7, n = 22).

A centre sequence u_1, ..., u_22 of length-22 ternary words is reduced, through the first
three centres, to a nine-type profile: the number of columns of each type
3 * (u_2 - u_1)[x] + (u_3 - u_1)[x]. Its *shape* is the sorted list of the nonzero type
counts. `TokushigeProduct.exists_good_word` turns a bound on the bad words of the centres
i = 4..14 over a product set into a good word. For a shape, `Tokushige7.certOK` checks such
bounds in the kernel: it multiplies one bank per block (`PackedWindows.windowsOK`), pruning
before each multiplication.

The accepted shapes are the 281 shapes of `../method-limits/problem12-k7/balanced-profiles/
GOOD-BALANCED-SHAPES.tsv`. Their parts are at most MAXPART = 22 = n, so there is a bank for every
block size. (Until math-formalize3-296, MAXPART was 16 and the 16 shapes with a part of 17 to 22
were left out: their banks cost about five times all the others together.)

For each shape the script simulates the kernel check. Before each multiplication it finds the
maximal entries (processing by decreasing total window value, so every entry meets its
dominators first). The certificate holds, per stage, a bit mask of the kept entries and, for
every other entry, the path to a dominating kept entry in the lookup tree that Lean builds
(`PackedWindows.Tree.ofList`). The bounds are the exact maxima of the base windows over all
products. Of the two block orders (ascending, descending) the cheaper one is used.

Generated modules (in `Mathproofs/Combinatorics/`):

* `TernaryTokushige7Banks`: `bankOf7`, the packed distributions of every balanced block of
  size s (1 <= s <= MAXPART) against every centre histogram; data only.
* `TernaryTokushige7BankChecks{A,...}`: the kernel checks of the banks, cut into runs of about
  equal kernel cost. Each balanced orientation is checked row by row in shards of at most
  BANK_SHARD_BUDGET `pickZ` evaluations (`BlockDist.bankRowsUpTo_shard`, then
  `Tokushige7.bankPartOK_of_rows`): a kernel evaluation's memory grows with its length, and
  shards keep every declaration near 3 GB. The parts are independent of each other.
* `TernaryTokushige7BankFacts`: `Tokushige7.BankFacts bankOf7 s` for every size, and
  `bankFacts_all`.
* `TernaryTokushige7Shapes{A,...}`: the certificates and `certOK bankOf7 c = true` for each.
* `TernaryTokushige7Accepted`: `accepted7`, `accepted7_ok` and the list `acceptedShapes7`.

The script only produces data and chooses how the finite check is cut into pieces. Lean
checks every piece; a wrong choice makes the build fail, it cannot make it prove anything
false.

Usage: generate_tokushige7.py <lean-root-dir>     (writes into Mathproofs/Combinatorics/)
       generate_tokushige7.py --stats             (costs only)
"""
import itertools
import os
import sys
from collections import Counter
from math import comb, factorial, prod

import numpy as np

sys.set_int_max_str_digits(0)

HERE = os.path.dirname(os.path.abspath(__file__))
SHAPES_TSV = os.path.join(HERE, "..", "method-limits", "problem12-k7", "balanced-profiles",
                          "GOOD-BALANCED-SHAPES.tsv")
N, K = 22, 7
B = 1 << 36           # packing base: every mass is below 3^22 < 2^35
MAXPART = 22
W0 = [(K + 1 - i if i <= K else 0, K + i + 1) for i in range(4, 2 * K + 1)]
SHAPE_MODULES = 10    # certificate modules, balanced by estimated kernel cost
BANK_MODULES = 8      # bank-check modules, balanced by `pickZ` iterations
BANK_SHARD_BUDGET = 40000   # `pickZ` iterations per row shard (one kernel evaluation)
MULT_COST = 25        # cost of one product, in witness window comparisons


def multi(a, b, c):
    return comb(a + b + c, a) * comb(b + c, b)


def comps(p):
    """`simplex p` in the order of `TernaryContingencyNumeric.simplex` is irrelevant here."""
    return [(i, j, p - i - j) for i in range(p + 1) for j in range(p - i + 1)]


def dist(m, h):
    """`BlockDist.distL m h`: block words of symbol counts m by agreements with a centre of
    symbol counts h."""
    p = sum(m)
    f = [0] * (p + 1)
    for x in comps(h[0]):
        if any(u > v for u, v in zip(x, m)):
            continue
        for y in comps(h[1]):
            z = tuple(t - u - v for t, u, v in zip(m, x, y))
            if min(z) < 0:
                continue
            f[x[0] + y[1] + z[2]] += multi(*x) * multi(*y) * multi(*z)
    return f


def enc(f):
    return sum(v * B ** i for i, v in enumerate(f))


def balanced_of(s):
    """`Tokushige7.balancedOf s`, in the same order."""
    q, r = divmod(s, 3)
    if r == 0:
        return [(q, q, q)]
    if r == 1:
        return [(q + 1, q, q), (q, q + 1, q), (q, q, q + 1)]
    return [(q + 1, q + 1, q), (q + 1, q, q + 1), (q, q + 1, q + 1)]


_BANK = {}


def bank(s):
    """Packed distributions of every balanced orientation and centre histogram of size s."""
    if s not in _BANK:
        seen = {}
        for m in balanced_of(s):
            for h in comps(s):
                seen.setdefault(enc(dist(m, h)), None)
        _BANK[s] = list(seen)
    return _BANK[s]


def tau(s):
    return multi(*balanced_of(s)[0])


def conds(R):
    """The set of `PackedWindows.condsOf W0 R`."""
    out = set()
    for a, b in W0:
        for q in range(R + 1):
            c = (max(a - q, 0), max(b - q, 0))
            if c[0] != c[1]:
                out.add(c)
    return sorted(out)


def tails(x, length):
    """tail t of the packed distribution x, for t = 0 .. length."""
    D = []
    for _ in range(length):
        D.append(x % B)
        x //= B
    t = [0] * (length + 1)
    for i in range(length - 1, -1, -1):
        t[i] = t[i + 1] + D[i]
    return t


def window_values(items, deg, C):
    """Window values (rows: items, columns: windows of C); all items have equal mass."""
    L = deg + 1
    rows = []
    for x in items:
        t = tails(x, L)
        rows.append([t[0] - (t[a] if a <= L else 0) + (t[b] if b <= L else 0) for a, b in C])
    return np.array(rows, dtype=np.int64)


def prune(items, deg, C):
    """Kept indices (in item order) and a witness (index into the kept list) for every other
    item. Items are processed by decreasing total window value, so every item meets its
    dominators first and the kept items are the maximal ones (one of each tie)."""
    V = window_values(items, deg, C)
    order = np.argsort(-V.sum(axis=1), kind="stable")
    keptV = np.empty((0, len(C)), dtype=np.int64)
    kept_list, witness = [], {}
    for i in order:
        if kept_list:
            hit = np.flatnonzero(np.all(keptV >= V[i], axis=1))
            if len(hit):
                witness[int(i)] = kept_list[int(hit[0])]
                continue
        kept_list.append(int(i))
        keptV = np.vstack([keptV, V[i]])
    kept = sorted(kept_list)
    pos = {i: j for j, i in enumerate(kept)}
    return kept, {i: pos[w] for i, w in witness.items()}


def tree_paths(n):
    """Paths (least significant bit first) to the leaves of `PackedWindows.Tree.ofList` on n
    entries: neighbours are paired up, an odd last tree is carried up unpaired."""
    trees = [("leaf", i) for i in range(n)]
    while len(trees) > 1:
        nxt = [("node", trees[j], trees[j + 1]) for j in range(0, len(trees) - 1, 2)]
        if len(trees) % 2:
            nxt.append(trees[-1])
        trees = nxt
    paths = {}

    def walk(t, code, depth):
        if t[0] == "leaf":
            paths[t[1]] = (code, depth)
        else:
            walk(t[1], code, depth + 1)
            walk(t[2], code | (1 << depth), depth + 1)

    if trees:
        walk(trees[0], 0, 0)
    return paths


def run(order):
    """Simulate `PackedWindows.runW` on the banks of `order`. Returns the steps, the final
    entries, the number of products and the number of witness window evaluations."""
    items = list(bank(order[0]))
    deg = order[0]
    steps, mults, wevals = [], 0, 0
    for k, s in enumerate(order[1:], 1):
        C = conds(sum(order[k:]))
        kept, wit_of = prune(items, deg, C)
        wevals += len(wit_of) * len(C)
        paths = tree_paths(len(kept))
        D = 2 ** max((d for _, d in paths.values()), default=0)
        wit, place = 0, 1
        for i in range(len(items)):
            if i in wit_of:
                wit += paths[wit_of[i]][0] * place
                place *= D
        steps.append((sum(1 << i for i in kept), wit, D))
        keptx = [items[i] for i in kept]
        items = [q * y for q in bank(s) for y in keptx]
        mults += len(items)
        deg += s
    return steps, items, mults, wevals


def certificate(shape):
    """(desc, steps, bounds, mass, mults, wevals) for the cheaper of the two block orders."""
    best = None
    for desc in (False, True):
        order = sorted(shape, reverse=desc)
        steps, out, mults, wevals = run(order)
        cost = wevals + 30 * mults
        if best is None or cost < best[0]:
            best = (cost, desc, steps, out, mults, wevals)
    _, desc, steps, out, mults, wevals = best
    T = prod(tau(s) for s in shape)
    bounds = []
    for a, b in W0:
        beta = 0
        for x in out:
            t = tails(x, N + 1)
            beta = max(beta, T - t[a] + (t[b] if b <= N else 0))
        bounds.append(beta)
    return desc, steps, bounds, T, mults, wevals


def profiles(shape):
    """Nine-type profiles (compositions of 22 into 9 labelled parts) of this shape."""
    c = Counter(shape)
    return factorial(9) // (factorial(9 - len(shape)) * prod(factorial(v) for v in c.values()))


def load_shapes():
    rows = [l.split("\t") for l in open(SHAPES_TSV).read().split("\n") if l.strip()]
    shapes = [list(map(int, r[0].split(","))) for r in rows]
    return [s for s in shapes if max(s) <= MAXPART], [s for s in shapes if max(s) > MAXPART]


def name_of(shape):
    return "_".join(map(str, shape))


def lean_list(xs, sep=", "):
    return "[" + sep.join(xs) + "]"


HEADER_NOTE = ("Generated by `research/ternary-hamming-burning-12/tokushige7-lean/"
               "generate_tokushige7.py`; do not edit.")


def write(root, name, text):
    path = os.path.join(root, "Mathproofs", "Combinatorics", name + ".lean")
    with open(path, "w") as f:
        f.write(text)
    print("wrote", path, len(text), "bytes")


def module_header(imports, title, lines):
    return ([f"import Mathproofs.Combinatorics.{i}" for i in imports] +
            ["", "/-!", f"# {title}", ""] + lines + ["", HEADER_NOTE, "-/", "",
                                                     "namespace Tokushige7", ""])


def gen_banks(root, sizes):
    out = module_header(["TernaryTokushige7Check"], "Banks for the k = 7 shape certificates", [
        "`bankOf7 s` lists the packed distributions `distP B m h` of every balanced block of",
        "size `s` (`m ∈ balancedOf s`) against every centre histogram `h` of size `s`, without",
        "repetitions. Data only: `TernaryTokushige7BankChecks*` checks them."])
    for s in sizes:
        out.append(f"/-- The bank of size {s} ({len(bank(s))} distributions). -/")
        out.append(f"def bank{s} : List Nat := " + lean_list([str(q) for q in bank(s)]))
        out.append("")
    out.append("/-- The bank of size `s`. -/")
    out.append("def bankOf7 : Nat → List Nat")
    for s in sizes:
        out.append(f"  | {s} => bank{s}")
    out.append("  | _ => []")
    out += ["", "end Tokushige7", ""]
    write(root, "TernaryTokushige7Banks", "\n".join(out))


def row_cost(s, a):
    """`pickZ` evaluations of `bankRowOK B m bank a` for a block of size s: for each centre
    histogram (a, b, s - a - b), `distP` sums over the first two rows of the table,
    C(a + 2, 2) * C(b + 2, 2) of them."""
    return comb(a + 2, 2) * sum(comb(b + 2, 2) for b in range(s - a + 1))


def pickz_cost(s, i):
    """`pickZ` evaluations of `bankPartOK bankOf7 s i`."""
    if i >= len(balanced_of(s)):
        return 0
    return sum(row_cost(s, a) for a in range(s + 1))


def row_shards(s):
    """Runs (a0, k) of consecutive rows of total cost at most BANK_SHARD_BUDGET (a row above
    it runs alone), covering the rows 0..s."""
    runs, a = [], 0
    while a <= s:
        a0, total = a, 0
        while a <= s and (a == a0 or total + row_cost(s, a) <= BANK_SHARD_BUDGET):
            total += row_cost(s, a)
            a += 1
        runs.append((a0, a - a0))
    return runs


def hist(m):
    return f"({m[0]}, {m[1]}, {m[2]})"


def bank_units(sizes):
    """The kernel checks of the banks, in size order: (s, i) for `bankPartOK bankOf7 s i` and
    (s, None) for `bankMassOK bankOf7 s`, with their estimated costs."""
    units = []
    for s in sizes:
        for i in range(3):
            units.append(((s, i), pickz_cost(s, i)))
        units.append(((s, None), len(bank(s))))
    return units


def cut_by_cost(items, cost, n):
    """Cut `items`, in order, into at most n runs of about equal total cost."""
    target = sum(cost) / n
    runs, cur, acc = [], [], 0
    for it, w in zip(items, cost):
        cur.append(it)
        acc += w
        if len(runs) < n - 1 and acc >= target * (len(runs) + 1):
            runs.append(cur)
            cur = []
    if cur:
        runs.append(cur)
    return runs


def gen_bank_checks(root, sizes):
    units = bank_units(sizes)
    runs = cut_by_cost([u for u, _ in units], [w for _, w in units], BANK_MODULES)
    tags = []
    for ri, run_ in enumerate(runs):
        tag = chr(ord("A") + ri)
        tags.append(tag)
        ss = sorted({s for s, _ in run_})
        cost = sum(pickz_cost(s, i) for s, i in run_ if i is not None)
        out = module_header(["TernaryTokushige7Banks"],
                            f"Bank checks for the k = 7 certificates, part {tag} "
                            f"({'size ' + str(ss[0]) if len(ss) == 1 else f'sizes {ss[0]}–{ss[-1]}'})", [
            "`bankPartOK bankOf7 s i`: every centre histogram of size `s` has the packed",
            "distribution of the `i`-th balanced orientation in the bank. It is checked row by row,",
            f"in shards of at most {BANK_SHARD_BUDGET} `pickZ` evaluations (`bankRows_s_i_rA`, rows",
            "`A, A + 1, …`). `bankMassOK bankOf7 s` checks the masses and the packing of the bank.",
            f"This part evaluates `pickZ` {cost} times. `TernaryTokushige7BankFacts` assembles the parts."])
        out += ["open BlockDist", ""]
        for s, i in run_:
            if i is None:
                out.append(f"theorem bankMass_{s} : bankMassOK bankOf7 {s} = true := by decide +kernel")
                out.append("")
            elif i >= len(balanced_of(s)):
                out.append(f"theorem bankPart_{s}_{i} : bankPartOK bankOf7 {s} {i} = true := by decide +kernel")
                out.append("")
            else:
                m = hist(balanced_of(s)[i])
                chain = f"(bankRowsUpTo_zero B {m} (bankOf7 {s}))"
                for a0, k in row_shards(s):
                    shard = f"bankRows_{s}_{i}_r{a0}"
                    out.append(f"theorem {shard} : (List.range {k}).all (fun j => bankRowOK B {m} "
                               f"(bankOf7 {s}) ({a0} + j)) = true := by decide +kernel")
                    chain = f"(bankRowsUpTo_shard (a := {a0}) (k := {k}) {chain} {shard})"
                out.append(f"theorem bankPart_{s}_{i} : bankPartOK bankOf7 {s} {i} = true :=")
                out.append(f"  bankPartOK_of_rows (m := {m}) rfl")
                out.append(f"    {chain}")
                out.append("")
        out += ["end Tokushige7", ""]
        write(root, f"TernaryTokushige7BankChecks{tag}", "\n".join(out))
    out = module_header([f"TernaryTokushige7BankChecks{t}" for t in tags],
                        "Bank facts for the k = 7 certificates", [
        "`BankFacts bankOf7 s` for every block size `s = 1, …, maxPart`, from the kernel checks of",
        "`TernaryTokushige7BankChecks*` and `bankFacts_of_checks`."])
    for s in sizes:
        out.append(f"theorem bankFacts_{s} : BankFacts bankOf7 {s} :=")
        out.append(f"  bankFacts_of_checks bankOf7 {s} bankPart_{s}_0 bankPart_{s}_1 bankPart_{s}_2 bankMass_{s}")
        out.append("")
    out.append("/-- The bank facts for every block size. -/")
    out.append("theorem bankFacts_all : ∀ s, 1 ≤ s → s ≤ maxPart → BankFacts bankOf7 s := by")
    out.append("  intro s h1 h2")
    out.append("  unfold maxPart at h2")
    alts = " ∨ ".join(f"s = {s}" for s in sizes)
    out.append(f"  rcases (show {alts} by omega) with " + " | ".join("rfl" for _ in sizes))
    out += [f"  · exact bankFacts_{s}" for s in sizes]
    out += ["", "end Tokushige7", ""]
    write(root, "TernaryTokushige7BankFacts", "\n".join(out))


def chunk_by_cost(certs, n):
    """Cut the certificates, in order, into n runs of about equal estimated kernel cost
    (witness comparisons plus MULT_COST per product; about 40 s per million on bakkie)."""
    return cut_by_cost(certs, [c[6] + MULT_COST * c[5] for c in certs], n)


def accepted_proof(tags):
    """`∀ c ∈ certsA ++ certsB ++ ⋯, …` from the parts, for the left-nested appends."""
    proof = f"certs{tags[0]}_ok"
    for t in tags[1:]:
        proof = f"List.forall_mem_append.2 ⟨{proof}, certs{t}_ok⟩"
    return proof


def gen_shapes(root, shapes, stats_only=False):
    certs = []
    for sh in shapes:
        desc, steps, bounds, T, mults, wevals = certificate(sh)
        assert 3 * sum(bounds) < T, sh
        certs.append((sh, desc, steps, bounds, T, mults, wevals))
    if stats_only:
        return certs
    chunks = chunk_by_cost(certs, SHAPE_MODULES)
    tags = []
    for ci, chunk in enumerate(chunks):
        tag = chr(ord("A") + ci)
        tags.append(tag)
        out = module_header(["TernaryTokushige7Banks"], f"k = 7 shape certificates, part {tag}", [
            f"{len(chunk)} shapes; `certOK bankOf7` of each is one kernel evaluation."])
        out += ["open PackedWindows", ""]
        names = []
        for sh, desc, steps, bounds, T, mults, wevals in chunk:
            nm = name_of(sh)
            names.append(nm)
            st = lean_list([f"⟨{m}, {w}, {D}⟩" for m, w, D in steps], ",\n    ")
            out.append(f"/-- Shape {sh}: {mults} products, {wevals} witness window comparisons. -/")
            out.append(f"def cert_{nm} : Cert where")
            out.append(f"  shape := {lean_list(map(str, sh))}")
            out.append(f"  desc := {'true' if desc else 'false'}")
            out.append(f"  bounds := {lean_list(map(str, bounds))}")
            out.append(f"  steps := {st}")
            out.append("")
            out.append(f"theorem cert_{nm}_ok : certOK bankOf7 cert_{nm} = true := by decide +kernel")
            out.append("")
        out.append(f"/-- The certificates of part {tag}. -/")
        out.append(f"def certs{tag} : List Cert :=\n  " + lean_list([f"cert_{nm}" for nm in names], ",\n  "))
        out.append("")
        proof = "fun _ h => absurd h List.not_mem_nil"
        for nm in reversed(names):
            proof = f"List.forall_mem_cons.2 ⟨cert_{nm}_ok,\n  {proof}⟩"
        out.append(f"theorem certs{tag}_ok : ∀ c ∈ certs{tag}, certOK bankOf7 c = true :=")
        out.append(f"  {proof}")
        out += ["", "end Tokushige7", ""]
        write(root, f"TernaryTokushige7Shapes{tag}", "\n".join(out))
    out = module_header([f"TernaryTokushige7Shapes{t}" for t in tags],
                        "The accepted shapes of the k = 7 certificates",
                        [f"{len(certs)} shapes, all parts at most {MAXPART}."])
    out += ["/-- All certificates. -/",
            "def accepted7 : List Cert := " + " ++ ".join(f"certs{t}" for t in tags), "",
            "theorem accepted7_ok : ∀ c ∈ accepted7, certOK bankOf7 c = true :=",
            "  " + accepted_proof(tags), "",
            "/-- The accepted shapes: sorted lists of the nonzero entries of a nine-type profile. -/",
            "def acceptedShapes7 : List (List Nat) :=\n  " + lean_list(
                [lean_list(map(str, c[0])) for c in certs], ",\n  "), "",
            "theorem acceptedShapes7_eq : accepted7.map Cert.shape = acceptedShapes7 := by",
            "  decide +kernel", "",
            "end Tokushige7", ""]
    write(root, "TernaryTokushige7Accepted", "\n".join(out))
    return certs


def main():
    shapes, dropped = load_shapes()
    sizes = list(range(1, MAXPART + 1))
    if sys.argv[1:] == ["--stats"]:
        certs = gen_shapes(None, shapes, stats_only=True)
        print("accepted shapes", len(certs), "profiles", sum(profiles(c[0]) for c in certs))
        print("dropped shapes", len(dropped), "profiles", sum(profiles(s) for s in dropped))
        print("products", sum(c[5] for c in certs), "witness comparisons", sum(c[6] for c in certs))
        for s in sizes:
            print("bank", s, len(bank(s)), "tau", tau(s), "pickZ", sum(pickz_cost(s, i) for i in range(3)))
        return
    root = sys.argv[1]
    gen_banks(root, sizes)
    gen_bank_checks(root, sizes)
    gen_shapes(root, shapes)


if __name__ == "__main__":
    main()
