#!/usr/bin/env python3
"""Generate the product-test certificate modules for H(21,3) and H(24,3).

For an instance `(n, L)`, every profile (x, a, b, c, d) of the first three centres gets a
certificate (`ProductCheck.Cert`):

* `volume`: the words outside the first three balls outnumber the later balls' volume.
* `separate`: balls 4..3+k one at a time, the later ones by volume.
* `product σ j`: the product set of the pull request's tested histograms, bounded by shape
  `j` of the table, with block `i` of the shape on column type `σ[i]`. Only the histogram
  field `m` of the pull request's row is used.
* `assumed j`: entry `j` of the instance's assumed profiles. It is not tested: the final
  theorem takes the blocking of the assumed profiles as a hypothesis.

The instances (`INSTANCES`):

* `21` (`L = 15`): `volume` for the 6,213 profiles outside the pull request's certificate,
  `separate` for the 421 profiles of `../dimension-21/H21-LITERAL-PROFILES.txt`, `product`
  for the 6,016 rows of `../dimension-21/H21-CERT.tsv.gz.b64`; no assumed profiles. Result:
  `ProductCheck.H21.no_cover_15 : ¬ HasHammingBurningCover 21 15`.
* `24` (`L = 17`): `volume` for the 4,681 profiles outside `../dimension-24/H24-CERT.tsv.gz`,
  `product` for its 14,342 ordinary rows (the rows' exact or envelope bounds are not used:
  the shapes below bound every tail exactly), and `assumed` for its 1,452 mixed rows, whose
  test set has a joint block over several column types (`mixed24`). Result:
  `ProductCheck.H24.no_cover_17 : (∀ p ∈ mixed24, Blocked 24 17 p) → ¬ HasHammingBurningCover 24 17`.

A shape is the list of a profile's nonempty block histograms. Its bounds are the exact
maxima, over all further centres, of the tails `T0 = n - L + 4, ..., n` of the product of
the block distributions. They are computed here by the same staged computation that
`PackedConv.shapeOK` runs in the kernel: banks of block distributions, multiplied stage by
stage, with a greedy dominance prune before each multiplication. The block order of each
shape is the one with the least simulated work.

Generated modules (in `Mathproofs/Combinatorics/`, `<n>` the dimension):

* `TernaryProductBanks<n>*`: the bank of every histogram used by a shape, with
  `BlockDist.BankFor` proved from `bankRowOK` shards.
* `TernaryProductTable<n>`: the shapes, the assumed profiles and the environment `env<n>`;
  data only.
* `TernaryProductShapes<n>*`: `ShapeSound` for every shape, from its banks and `shapeOK`.
* `TernaryProductRows<n>*`: the certificates, checked in shards (runs of rows, of cells or
  of profiles). Each shard proves a segment (`LeavesSeg`, `CellsSeg` or `RowsSeg`) that
  mentions no certificate, so a row or a cell may be split between modules.
* `TernaryProductRows<n>`: joins the segments and applies `ProductCheck.no_cover_of_certs`.

The script only produces data and chooses how the finite check is cut into pieces. Lean
checks every piece; a wrong choice makes the build fail or run slowly, it cannot make it
prove anything false.

Usage: generate_product.py <lean-root-dir> [21] [24]   (writes into Mathproofs/Combinatorics/;
                                                      default: every instance)
       generate_product.py --stats [21] [24]          (plan and costs only)
"""
import base64
import gzip
import itertools
import os
import sys
from math import comb, prod

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "two-centre-lean"))
from generate_rows import ball_volumes, outside_three  # noqa: E402

KINDS = ["aaa", "aab", "aba", "abb", "abc"]
# The representative column of each type: relabelled symbols of the first three centres.
REPS = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2)]

# Kernel budgets, measured on bakkie with Lean 4.35.0. Certificate units are evalFour
# evaluations (about 2.5 ms each); a volume certificate costs about 0.35 units, a product
# certificate about 2.5 and an assumed one (a walk along the assumed list) about 0.2. A
# certificate module's memory grows by about 0.1 GB per second of kernel work, so a module of
# 4,000 units peaks near 3 GB. Bank units are pickZ iterations (about 0.12 ms each); shape
# units are the simulated multiplications plus comparisons / 20 (about 1.1 ms each).
LEAF_BUDGET = 900
ROW_MODULE_BUDGET = 4000
BANK_SHARD_BUDGET = 40000
BANK_MODULE_BUDGET = 300000
SHAPE_MODULE_BUDGET = 15000
VOLUME_UNITS = 0.35
PRODUCT_UNITS = 2.5
ASSUMED_UNITS = 0.2

PREFIX = "Mathproofs.Combinatorics."


# ----------------------------------------------------------------------------------------
# Instances


def read_h21():
    """Product histograms of `H21-CERT.tsv.gz.b64` and the separate profiles."""
    path = os.path.join(HERE, "..", "dimension-21", "H21-CERT.tsv.gz.b64")
    raw = gzip.decompress(base64.b64decode(open(path, "rb").read())).decode()
    product = {}
    for line in raw.splitlines():
        fields = line.split("\t")
        p = tuple(map(int, fields[0].split(",")))
        m = list(map(int, fields[2].split(",")))
        product[p] = tuple(tuple(m[3 * i:3 * i + 3]) for i in range(5))
    path = os.path.join(HERE, "..", "dimension-21", "H21-LITERAL-PROFILES.txt")
    separate = {tuple(map(int, line.split())) for line in open(path) if line.strip()}
    return product, separate, []


def read_h24():
    """Product histograms of the ordinary rows of `H24-CERT.tsv.gz` (field `cut` is 0) and
    the profiles of its mixed rows, in profile order."""
    path = os.path.join(HERE, "..", "dimension-24", "H24-CERT.tsv.gz")
    product, mixed = {}, []
    for line in gzip.decompress(open(path, "rb").read()).decode().splitlines():
        fields = line.split("\t")
        p = tuple(map(int, fields[0].split(",")))
        if int(fields[5] or 0):
            mixed.append(p)
            continue
        m = list(map(int, fields[2].split(",")))
        assert len(m) == 15, p
        product[p] = tuple(tuple(m[3 * i:3 * i + 3]) for i in range(5))
    return product, set(), sorted(mixed)


class Instance:
    """One dimension: the parameters of `ProductCheck.Env` and its certificate source."""

    def __init__(self, n, L, beta, base_bits, k_sep, read, assumed_name=None, assumed_doc=()):
        self.N, self.L = n, L
        self.BETA = beta                 # packing width of evalThree / evalFour
        self.BASE = 1 << base_bits       # packing base of the block distributions
        self.K_SEP = k_sep               # balls 4..3+K_SEP one at a time in the separate test
        self.T0 = n - L + 4              # first bounded tail: ball 4 has radius L - 4
        self.TDOM = n                    # the dominance prune compares the tails 0..TDOM
        self.CAP3 = ball_volumes(n, range(L - 3))
        self.CAPK = ball_volumes(n, range(L - 3 - k_sep))
        self.NS = f"ProductCheck.H{n}"
        self.ENV = f"env{n}"
        self.read = read
        self.assumed_name = assumed_name  # Lean name of the assumed profiles, if any
        self.assumed_doc = list(assumed_doc)
        assert 3 ** n < 2 ** beta - 1 and 3 ** n < self.BASE - 1

    def module(self, kind, index=None):
        return f"TernaryProduct{kind}{self.N}" + ("" if index is None else suffix(index))


INSTANCES = {
    21: Instance(21, 15, 34, 36, 4, read_h21),
    24: Instance(24, 17, 39, 40, 0, read_h24, "mixed24", [
        "The profiles of the 1,452 mixed rows of the pull request's certificate",
        "`H24-CERT.tsv.gz`, in profile order. Their test set has a joint block over several",
        "column types, which `ProductCheck` does not cover: `no_cover_17` assumes that they",
        "are blocked."]),
}


# ----------------------------------------------------------------------------------------
# Block distributions and banks (`BlockDist.distL`, `BlockDist.bankRowOK`)


def multi(a, b, c):
    return comb(a + b + c, a) * comb(b + c, b)


def comps(p):
    return [(i, j, p - i - j) for i in range(p + 1) for j in range(p - i + 1)]


def dist(m, h):
    """Entry k: block words with symbol counts m agreeing with a centre of counts h in k places."""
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
    return tuple(f)


def enc(f, base):
    return sum(c * base ** k for k, c in enumerate(f))


BANKS = {}


def bank(m):
    """The distinct distributions of m, in the order `bankRowOK` meets them."""
    if m not in BANKS:
        seen = {}
        for h in comps(sum(m)):
            seen.setdefault(dist(m, h), None)
        BANKS[m] = list(seen)
    return BANKS[m]


def bank_row_cost(m, a):
    p = sum(m)
    return (a + 1) * (a + 2) // 2 * sum((b + 1) * (b + 2) // 2 for b in range(p - a + 1))


# ----------------------------------------------------------------------------------------
# Shapes (`PackedConv.stages`, `PackedConv.prune`, `PackedConv.domN`)


def tails(f, tdom):
    t = [0] * (tdom + 1)
    s = 0
    for k in range(len(f) - 1, -1, -1):
        s += f[k]
        if k <= tdom:
            t[k] = s
    return tuple(t)


def conv(a, b):
    f = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    f[i + j] += x * y
    return tuple(f)


def prune(items):
    """`PackedConv.prune` with `domN`: keep x unless an already kept y dominates it."""
    kept, cmps = [], 0
    for x in items:
        hit = False
        for y in kept:
            cmps += 1
            if all(u <= v for u, v in zip(x[1], y[1])):
                hit = True
                break
        if not hit:
            kept.insert(0, x)
    return kept, cmps


def run_stages(order, tdom):
    """`stages` for the banks of `order`, innermost first. Returns the final products, the
    number of multiplications and of comparisons."""
    items = [(f, tails(f, tdom)) for f in bank(order[0])]
    mults = cmps = 0
    for m in order[1:]:
        kept, c = prune(items)
        cmps += c
        items = []
        for q in bank(m):
            for x in kept:
                g = conv(q, x[0])
                items.append((g, tails(g, tdom)))
        mults += len(items)
    return items, mults, cmps


def plan_shape(inst, key):
    best = None
    for order in sorted(set(itertools.permutations(key))):
        items, mults, cmps = run_stages(list(order), inst.TDOM)
        cost = mults + cmps / 20
        if best is None or cost < best[0]:
            best = (cost, order, items)
    cost, order, items = best
    bound = [max(x[1][t] for x in items) for t in range(inst.T0, inst.N + 1)]
    total = prod(multi(*m) for m in key)
    assert sum(bound) < total, (key, sum(bound), total)
    ms = list(reversed(order)) + [(0, 0, 0)] * (5 - len(order))
    return {"key": key, "ms": ms, "bound": bound, "cost": cost, "total": total}


# ----------------------------------------------------------------------------------------
# Certificates


def certificates(inst):
    """The certificate of every profile, and the assumed profiles in order."""
    product, separate, assumed = inst.read()
    u = outside_three(inst.N, inst.L)
    assert len(u) == comb(inst.N + 4, 4)
    tested = [set(product), separate, set(assumed)]
    assert sum(map(len, tested)) == len(set().union(*tested)), "a profile with two certificates"
    assert set().union(*tested) <= set(u) and len(assumed) == len(set(assumed))
    index = {p: j for j, p in enumerate(assumed)}
    certs = {}
    for p, val in u.items():
        if p in product:
            certs[p] = ("product", product[p])
        elif p in separate:
            certs[p] = ("separate",)
        elif p in index:
            certs[p] = ("assumed", index[p])
        else:
            assert val > inst.CAP3, p
            certs[p] = ("volume",)
    return certs, assumed


def check_fit(inst, p, m):
    """The conditions of `ProductCheck.fitOK`, in Python."""
    assert all(sum(m[k]) == p[k] for k in range(5)), (p, m)
    n, L = inst.N, inst.L
    for j, cap in enumerate((n - L, n - L + 1, n - L + 2)):
        assert sum(m[k][REPS[k][j]] for k in range(5)) <= cap, (p, m, j)


def fit(m, ms):
    """σ: the column type carrying each block of the shape."""
    free, sigma = list(range(5)), []
    for h in ms:
        k = next(k for k in free if m[k] == h)
        free.remove(k)
        sigma.append(KINDS[k])
    return sigma


def cert_units(inst, p, cert):
    if cert[0] == "volume":
        return VOLUME_UNITS
    if cert[0] == "separate":
        d = p[4]
        return 1 + inst.K_SEP * (d + 1) * (d + 2) // 2
    if cert[0] == "assumed":
        return ASSUMED_UNITS
    return PRODUCT_UNITS


# ----------------------------------------------------------------------------------------
# Lean text


def lean_list(items):
    return "[" + ", ".join(items) + "]"


def wrapped_list(items, per_line, indent):
    """A Lean list literal over several lines, `per_line` items each."""
    items = list(items)
    rows = [", ".join(items[i:i + per_line]) for i in range(0, len(items), per_line)]
    return [indent + "[" + (",\n" + indent + " ").join(rows) + "]"]


def hist(m):
    return f"({m[0]}, {m[1]}, {m[2]})"


def bank_name(m):
    return f"bank_{m[0]}_{m[1]}_{m[2]}"


def cert_text(cert):
    if cert[0] == "volume":
        return ".volume"
    if cert[0] == "separate":
        return ".separate"
    if cert[0] == "assumed":
        return f".assumed {cert[1]}"
    _, sigma, j = cert
    return f".product {lean_list('.' + k for k in sigma)} {j}"


def header(title, body, imports):
    lines = [f"import {PREFIX}{i}" for i in imports]
    lines += ["", "/-!", f"# {title}", "",
              "Generated by `research/ternary-hamming-burning-12/product-histogram-lean/"
              "generate_product.py`."]
    lines += body + ["-/", ""]
    return lines


def suffix(i):
    return chr(ord("A") + i)


def take_runs(costs, budget):
    """Consecutive runs of total at most `budget`; an item above it runs alone."""
    runs, i = [], 0
    while i < len(costs):
        i0, total = i, 0
        while i < len(costs) and (i == i0 or total + costs[i] <= budget):
            total += costs[i]
            i += 1
        runs.append((i0, i - i0, total))
    return runs


def pack(items, weight, budget):
    """Cut a sequence into consecutive groups of total weight at most `budget`."""
    groups, current, total = [], [], 0
    for item in items:
        w = weight(item)
        if current and total + w > budget:
            groups.append(current)
            current, total = [], 0
        current.append(item)
        total += w
    if current:
        groups.append(current)
    return groups


def bank_module(inst, index, ms):
    out = header(f"Banks for `H({inst.N},3)`, part {suffix(index)}",
                 ["", "For each tested histogram `m`: the packed agreement distributions of all",
                  "block centres (`bank_*`), checked row by row (`bankRowOK`) and for validity",
                  "(`validOK`), giving `BlockDist.BankFor`."],
                 ["TernaryProductCheck"])
    out += [f"namespace {inst.NS}", "open ProductCheck BlockDist", ""]
    work, B = 0, inst.BASE
    for m in ms:
        p = sum(m)
        name = bank_name(m)
        out.append(f"def {name} : List Nat :=")
        out.append("  " + lean_list(str(enc(f, B)) for f in bank(m)))
        out.append("")
        runs = take_runs([bank_row_cost(m, a) for a in range(p + 1)], BANK_SHARD_BUDGET)
        chain = f"(bankRowsUpTo_zero {B} {hist(m)} {name})"
        for a0, k, total in runs:
            shard = f"{name}_r{a0}"
            out.append(f"theorem {shard} : (List.range {k}).all (fun i => bankRowOK {B} "
                       f"{hist(m)} {name} ({a0} + i)) = true := by decide +kernel")
            chain = f"(@bankRowsUpTo_shard {B} {hist(m)} {name} {a0} {k} {chain} {shard})"
            work += total
        out.append("")
        out.append(f"theorem {name}_valid : {name}.all (validOK {B} (tau {hist(m)}) {p + 1}) = "
                   "true := by decide +kernel")
        out.append("")
        out.append(f"theorem {name}_sound : BankFor {B} {hist(m)} (tau {hist(m)}) {name} :=")
        out.append(f"  bankFor_of_rows {chain} {name}_valid")
        out.append("")
    out += [f"end {inst.NS}", ""]
    return "\n".join(out), work


def table_module(inst, shape_groups, assumed):
    n, L, env = inst.N, inst.L, inst.ENV
    if inst.K_SEP:
        separate = (f"separate test with {inst.K_SEP} balls, the volume {inst.CAPK:,} of balls "
                    f"{4 + inst.K_SEP}..{L},")
    else:
        separate = "no separate test,"
    if inst.assumed_name:
        rest = f"the shape table and the assumed profiles `{inst.assumed_name}`."
    else:
        rest = "the shape table and no assumed profiles."
    body = ["", "The block histograms of each shape, in the order of the packed computation,",
            f"and bounds on the tails {inst.T0}..{n} of the product of their agreement",
            f"distributions. `{env}` is the certificate environment: dimension {n}, burning",
            f"sequences of length {L}, packing width {inst.BETA}, the volume {inst.CAP3:,} of "
            f"balls 4..{L},", separate, rest, "Data only: the bounds are proved in",
            f"`{inst.module('Shapes')}*`."]
    out = header(f"Shapes for `H({n},3)`", body, ["TernaryProductCheck"])
    out += [f"namespace {inst.NS}", "open ProductCheck", ""]
    for g, group in enumerate(shape_groups):
        for j, shape in group:
            out.append(f"def shape_{j} : Shape :=")
            out.append(f"  ⟨{lean_list(hist(m) for m in shape['ms'])},")
            out.append(f"    {lean_list(str(b) for b in shape['bound'])}⟩")
        out.append("")
        out.append(f"def chunk{suffix(g)} : List Shape :=")
        out.append("  " + lean_list(f"shape_{j}" for j, _ in group))
        out.append("")
    out.append(f"def table{n} : List Shape :=")
    out.append("  " + " ++ ".join(f"chunk{suffix(g)}" for g in range(len(shape_groups))))
    out.append("")
    if inst.assumed_name:
        doc = list(inst.assumed_doc)
        doc[0] = "/-- " + doc[0]
        doc[-1] += " -/"
        out += doc
        out.append(f"def {inst.assumed_name} : List TernaryCover.TripleMultiplicity :=")
        out += wrapped_list((f"({', '.join(map(str, p))})" for p in assumed), 8, "  ")
        out.append("")
        assumed_term = inst.assumed_name
    else:
        assumed_term = "[]"
    out.append(f"def {env} : Env := ⟨{n}, {L}, {inst.BETA}, {inst.CAP3}, {inst.K_SEP}, "
               f"{inst.CAPK}, table{n}, {assumed_term}⟩")
    out += ["", f"end {inst.NS}", ""]
    return "\n".join(out)


def shape_module(inst, g, group, bank_module_of):
    needed = sorted({bank_module_of[m] for _, s in group for m in s["ms"]})
    out = header(f"Shape bounds for `H({inst.N},3)`, part {suffix(g)}",
                 ["", "`ShapeSound` for the shapes of `chunk" + suffix(g) + "`: the staged packed",
                  "computation over the banks (`shapeOK`), checked by the kernel."],
                 [inst.module("Table")] + [inst.module("Banks", b) for b in needed])
    out += [f"namespace {inst.NS}", "open ProductCheck PackedConv", ""]
    B, N, T0 = inst.BASE, inst.N, inst.T0
    for j, shape in group:
        banks = lean_list(bank_name(m) for m in shape["ms"])
        forall2 = "Forall2.nil"
        for m in reversed(shape["ms"]):
            forall2 = f"(Forall2.cons {bank_name(m)}_sound {forall2})"
        out.append(f"theorem shape_{j}_ok : shapeOK {B} {N} {T0} {banks} shape_{j}.bound = true :="
                   " by decide +kernel")
        out.append(f"theorem shape_{j}_sound : ShapeSound {T0} shape_{j} :=")
        out.append(f"  shapeSound_of_banks (B := {B}) (T := {N}) (by decide) {forall2}")
        out.append(f"    (by decide +kernel) (by decide +kernel) (by decide) shape_{j}_ok"
                   " (by decide +kernel)")
        out.append("")
    chain = f"(sound_nil {T0})"
    for j, _ in reversed(group):
        chain = f"(sound_cons shape_{j}_sound {chain})"
    out.append(f"theorem chunk{suffix(g)}_sound : ∀ s ∈ chunk{suffix(g)}, ShapeSound {T0} s :=")
    out.append(f"  {chain}")
    out += ["", f"end {inst.NS}", ""]
    return "\n".join(out)


def plan_rows(inst, units):
    """Shards in order of (x, a, b, c): ('rows', x, a0, k, w) for a run of light rows,
    ('cells', x, a, b0, k, w) for a run of light cells of a heavy row, and
    ('leaves', x, a, b, c0, k, w) for a run of profiles of a heavy cell."""
    N = inst.N

    def cell_w(x, a, b):
        return sum(units[(x, a, b, c)] for c in range(N - x - a - b + 1))

    def row_w(x, a):
        return sum(cell_w(x, a, b) for b in range(N - x - a + 1))

    shards = []
    for x in range(N + 1):
        a = 0
        while a <= N - x:
            if row_w(x, a) <= LEAF_BUDGET:
                a0, w = a, 0
                while a <= N - x and row_w(x, a) <= LEAF_BUDGET and w + row_w(x, a) <= LEAF_BUDGET:
                    w += row_w(x, a)
                    a += 1
                shards.append(("rows", x, a0, a - a0, w))
                continue
            b = 0
            while b <= N - x - a:
                if cell_w(x, a, b) <= LEAF_BUDGET:
                    b0, w = b, 0
                    while b <= N - x - a and cell_w(x, a, b) <= LEAF_BUDGET \
                            and w + cell_w(x, a, b) <= LEAF_BUDGET:
                        w += cell_w(x, a, b)
                        b += 1
                    shards.append(("cells", x, a, b0, b - b0, w))
                    continue
                runs = take_runs([units[(x, a, b, c)] for c in range(N - x - a - b + 1)], LEAF_BUDGET)
                shards.extend(("leaves", x, a, b, c0, k, w) for c0, k, w in runs)
                b += 1
            a += 1
    return shards


def shard_name(shard):
    return "_".join(str(i) for i in shard[1:-2])


def shard_theorems(inst, shard, lean_cert):
    """The kernel check of one shard and the segment it proves."""
    N, env = inst.N, inst.ENV

    def cell_list(x, a, b):
        return lean_list(lean_cert[(x, a, b, c)] for c in range(N - x - a - b + 1))

    name = shard_name(shard)
    if shard[0] == "rows":
        _, x, a0, k, _ = shard
        data = lean_list(lean_list(cell_list(x, a, b) for b in range(N - x - a + 1))
                         for a in range(a0, a0 + k))
        check = f"rowsOK {env} {x} {a0} {data}"
        seg, lemma = f"RowsSeg {env} {x} {a0} {a0 + k}", "rowsSeg_of_rowsOK"
    elif shard[0] == "cells":
        _, x, a, b0, k, _ = shard
        data = lean_list(cell_list(x, a, b) for b in range(b0, b0 + k))
        check = f"cellsOK {env} {x} {a} {b0} {data}"
        seg, lemma = f"CellsSeg {env} {x} {a} {b0} {b0 + k}", "cellsSeg_of_cellsOK"
    else:
        _, x, a, b, c0, k, _ = shard
        data = lean_list(lean_cert[(x, a, b, c)] for c in range(c0, c0 + k))
        check = f"leavesOK {env} {x} {a} {b} {c0} {data}"
        seg, lemma = f"LeavesSeg {env} {x} {a} {b} {c0} {c0 + k}", "leavesSeg_of_leavesOK"
    return [f"theorem s_{name} : {check} = true := by decide +kernel",
            f"theorem seg_{name} : {seg} := {lemma} s_{name} rfl", ""]


def rows_module(inst, index, shards, lean_cert):
    first, last = shards[0], shards[-1]
    out = header(f"Certificates for `H({inst.N},3)`, part {suffix(index)}",
                 ["", f"Shards `{shard_name(first)}` to `{shard_name(last)}`, each checked by the",
                  "kernel; the `seg_*` theorems record the segments of profiles they cover."],
                 [inst.module("Table")])
    out += [f"namespace {inst.NS}", "open ProductCheck", ""]
    for shard in shards:
        out += shard_theorems(inst, shard, lean_cert)
    out += [f"end {inst.NS}", ""]
    return "\n".join(out)


def join(terms, lemma):
    chain = terms[0]
    for t in terms[1:]:
        chain = f"({lemma} {chain} {t})"
    return chain


def row_chain(x, shards):
    """A proof of `RowsSeg env x 0 (N - x + 1)` from the segments of the shards of `x`."""
    rows, i = [], 0
    while i < len(shards):
        if shards[i][0] == "rows":
            rows.append(f"seg_{shard_name(shards[i])}")
            i += 1
            continue
        a, cells = shards[i][2], []
        while i < len(shards) and shards[i][0] != "rows" and shards[i][2] == a:
            if shards[i][0] == "cells":
                cells.append(f"seg_{shard_name(shards[i])}")
                i += 1
                continue
            b, leaves = shards[i][3], []
            while i < len(shards) and shards[i][0] == "leaves" and shards[i][2:4] == (a, b):
                leaves.append(f"seg_{shard_name(shards[i])}")
                i += 1
            cells.append(f"(cellsSeg_of_leaves {join(leaves, 'leavesSeg_trans')} (by decide) rfl)")
        rows.append(f"(rowsSeg_of_cells {join(cells, 'cellsSeg_trans')} (by decide) rfl)")
    return join(rows, "rowsSeg_trans")


def assembly_module(inst, row_modules, shape_groups, shards):
    N, L, K, T0, env = inst.N, inst.L, inst.K_SEP, inst.T0, inst.ENV
    imports = [inst.module("Shapes", g) for g in range(len(shape_groups))]
    imports += [inst.module("Rows", r) for r in range(row_modules)]
    body = ["", "Collects the shape bounds and the certificate segments and applies",
            "`ProductCheck.no_cover_of_certs`."]
    if inst.assumed_name:
        title = f"No burning sequence of length {L} in `H({N},3)`, given the assumed profiles"
        body += [f"The profiles of `{inst.assumed_name}` are not checked: `no_cover_{L}` takes",
                 "their blocking as a hypothesis."]
    else:
        title = f"No burning sequence of length {L} in `H({N},3)`"
    out = header(title, body, imports)
    out += [f"namespace {inst.NS}", "open TernaryCover TwoCentre PackedBox ProductCheck", ""]
    out += [
        f"theorem box_nodup0 : increasing (boxIdx (capsT {N} {L} 0)) = true := by decide +kernel",
        "",
        f"theorem box_nodupK : ∀ j, j < {K} → increasing (boxIdx (capsT {N} {L} (3 + j))) = true :=",
        "  by decide +kernel",
        "",
        f"theorem digits_fit : 3 ^ {N} < 2 ^ {inst.BETA} - 1 := by decide +kernel",
        "",
        f"theorem capacity3 : (ballSlice {N} 0 {L - 3}).sum ≤ {inst.CAP3} := by",
        "  rw [← fastBallRow_eq_slice]",
        "  decide +kernel",
        "",
        f"theorem capacityK : (ballSlice {N} 0 {L - 3 - K}).sum ≤ {inst.CAPK} := by",
        "  rw [← fastBallRow_eq_slice]",
        "  decide +kernel",
        "",
    ]
    chain = "chunkA_sound"  # `++` associates to the left
    for g in range(1, len(shape_groups)):
        chain = f"(sound_append {chain} chunk{suffix(g)}_sound)"
    out += [f"theorem table{N}_sound : ∀ s ∈ table{N}, ShapeSound {T0} s :=", f"  {chain}", ""]
    out += [
        f"theorem {env}_sound : EnvSound {env} where",
        "  hkL := by decide",
        "  hLn := by decide",
        "  hβ := by decide",
        "  hnd0 := box_nodup0",
        "  hndK := box_nodupK",
        "  h3 := digits_fit",
        "  hcap3 := capacity3",
        "  hcapK := capacityK",
        f"  htable := table{N}_sound",
        "",
    ]
    for x in range(N + 1):
        out += [f"theorem row_{x} : RowsSeg {env} {x} 0 {N - x + 1} :=",
                f"  {row_chain(x, [s for s in shards if s[1] == x])}", ""]
    chain = f"(allRows_zero {env})"
    for x in range(N + 1):
        chain = f"(@allRows_succ {env} {x} {x + 1} {N - x + 1} {chain} row_{x} (by decide) rfl)"
    out += [f"theorem all_rows : AllRows {env} {N + 1} :=", f"  {chain}", ""]
    if inst.assumed_name:
        out += [f"theorem no_cover_{L} (h : ∀ p ∈ {inst.assumed_name}, Blocked {N} {L} p) :",
                f"    ¬ HasHammingBurningCover {N} {L} :=",
                f"  no_cover_of_certs {env}_sound h all_rows (by decide)", ""]
    else:
        out += [f"theorem no_cover_{L} : ¬ HasHammingBurningCover {N} {L} :=",
                f"  no_cover_of_certs {env}_sound (fun _ h => nomatch h) all_rows (by decide)", ""]
    out += [f"end {inst.NS}", ""]
    return "\n".join(out)


# ----------------------------------------------------------------------------------------


def generate(inst, root):
    """Plan the instance; write its modules into `root` unless it is None."""
    certs, assumed = certificates(inst)
    product = {p: c[1] for p, c in certs.items() if c[0] == "product"}
    for p, m in product.items():
        check_fit(inst, p, m)
    keys = sorted({tuple(sorted(h for h in m if sum(h))) for m in product.values()},
                  key=lambda k: (len(k), k))
    shapes = [plan_shape(inst, key) for key in keys]
    # shape modules, numbered in module order
    order = sorted(range(len(shapes)), key=lambda i: shapes[i]["key"])
    shape_groups_raw = pack(order, lambda i: shapes[i]["cost"], SHAPE_MODULE_BUDGET)
    numbered, shape_groups, index_of = 0, [], {}
    for group in shape_groups_raw:
        g = []
        for i in group:
            g.append((numbered, shapes[i]))
            index_of[shapes[i]["key"]] = numbered
            numbered += 1
        shape_groups.append(g)
    # certificates in Lean syntax
    lean_cert = {}
    units = {}
    for p, c in certs.items():
        key4 = p[:4]
        if c[0] == "product":
            key = tuple(sorted(h for h in c[1] if sum(h)))
            j = index_of[key]
            shape = shapes[[s["key"] for s in shapes].index(key)]
            lean_cert[key4] = cert_text(("product", fit(c[1], shape["ms"]), j))
        else:
            lean_cert[key4] = cert_text(c)
        units[key4] = cert_units(inst, p, c)
    # banks
    hists = sorted({m for s in shapes for m in s["ms"]}, key=lambda m: (sum(m), m))
    bank_groups = pack(hists, lambda m: sum(bank_row_cost(m, a) for a in range(sum(m) + 1)),
                       BANK_MODULE_BUDGET)
    bank_module_of = {m: g for g, group in enumerate(bank_groups) for m in group}
    shards = plan_rows(inst, units)
    row_groups = pack(shards, lambda sh: sh[-1], ROW_MODULE_BUDGET)
    kinds = ("volume", "separate", "product", "assumed")
    counts = {k: sum(1 for c in certs.values() if c[0] == k) for k in kinds}
    print(f"H({inst.N},3), L = {inst.L}: profiles {len(certs)}: {counts}")
    print(f"shapes {len(shapes)} in {len(shape_groups)} modules; simulated cost "
          f"{sum(s['cost'] for s in shapes):.0f}, heaviest {max(s['cost'] for s in shapes):.0f}")
    print(f"banks {len(hists)} in {len(bank_groups)} modules; pickZ iterations "
          f"{sum(sum(bank_row_cost(m, a) for a in range(sum(m) + 1)) for m in hists)}")
    print(f"row shards {len(shards)} in {len(row_groups)} modules; units {sum(units.values()):.0f}")
    if root is None:
        for s in sorted(shapes, key=lambda s: -s["cost"])[:5]:
            print("  shape", s["key"], "cost", round(s["cost"]), "ms", s["ms"])
        return

    def write(name, text):
        with open(os.path.join(root, name + ".lean"), "w") as f:
            f.write(text)

    for g, group in enumerate(bank_groups):
        text, work = bank_module(inst, g, group)
        write(inst.module("Banks", g), text)
        print(f"  {inst.module('Banks', g)}: {len(group)} banks, {work} iterations")
    write(inst.module("Table"), table_module(inst, shape_groups, assumed))
    for g, group in enumerate(shape_groups):
        write(inst.module("Shapes", g), shape_module(inst, g, group, bank_module_of))
        print(f"  {inst.module('Shapes', g)}: {len(group)} shapes, "
              f"cost {sum(s['cost'] for _, s in group):.0f}")
    for r, group in enumerate(row_groups):
        write(inst.module("Rows", r), rows_module(inst, r, group, lean_cert))
        print(f"  {inst.module('Rows', r)}: {len(group)} shards, "
              f"units {sum(sh[-1] for sh in group):.0f}, "
              f"heaviest shard {max(sh[-1] for sh in group):.0f}")
    write(inst.module("Rows"), assembly_module(inst, len(row_groups), shape_groups, shards))


def main():
    args = sys.argv[1:]
    if not args:
        sys.exit(__doc__)
    target, dims = args[0], [int(a) for a in args[1:]] or sorted(INSTANCES)
    root = None if target == "--stats" else os.path.join(target, "Mathproofs", "Combinatorics")
    for n in dims:
        generate(INSTANCES[n], root)


if __name__ == "__main__":
    main()
