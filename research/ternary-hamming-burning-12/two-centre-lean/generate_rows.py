#!/usr/bin/env python3
"""Generate the sharded two-centre certificate modules for H(15,3) and H(18,3).

The generated modules prove `TwoCentre.RowsUpTo n L beta cap3 cap5 x (n - x + 1)` for every
leading multiplicity `x`. They do so from shard theorems checked by `decide +kernel`. A shard is a run of whole rows (`checkRows`); for a row above the budget,
a run of cells inside it (`checkCells`); and for a cell above the budget, a run of profiles
inside it (`checkLeaves`).

The kernel's work is dominated by the profiles that pass the plain volume test's
threshold (the *survivors*, with `U <= cap3`). For each of them `minFour` evaluates
`C(d+3, 3)` packed states per further centre, where `d` is the number of `abc` columns.
The cost of a shard is therefore estimated as

    #profiles + sum over survivors of 2 * C(d+3, 3),

and the shard budget caps this per kernel check, which bounds the kernel's memory per
declaration. The resident memory of a module also grows with its total cost, so the
shards are cut, in order, into modules under a second budget. Each module imports the
previous one and continues its chain of rows (`rows_x_a`). `U` comes from an exact dynamic program in this script (`outside_three`).

The script only chooses how the finite check is cut into pieces. Lean checks every piece,
and `TwoCentre.no_cover_of_rows` assembles them. A wrong cut or a wrong cost estimate makes
the build fail or run slowly; it cannot make it prove anything false.

It also writes the aggregator `TernaryTwoCentreRows<n>.lean`, which collects the rows and
proves `¬ HasHammingBurningCover n L`.

Usage: generate_rows.py <lean-root-dir>   (writes into Mathproofs/Combinatorics/)
       generate_rows.py --stats <n> <x> <a> [<b>]   (cost of a row or a cell)
"""
import os
import sys
from math import comb

INSTANCES = {
    # n: (L, beta, cap3, cap5, shard budget, module budget)
    15: (11, 24, 1860906, 152532, 10000, 100000),
    18: (13, 29, 65985902, 7504604, 6000, 80000),
}

# Increments of the three agreement counters, for the symbols a, b, c, on the
# representative columns aaa, aab, aba, abb, abc of the first three centres.
STEPS = [
    [(1, 1, 1), (0, 0, 0), (0, 0, 0)],
    [(1, 1, 0), (0, 0, 1), (0, 0, 0)],
    [(1, 0, 1), (0, 1, 0), (0, 0, 0)],
    [(1, 0, 0), (0, 1, 1), (0, 0, 0)],
    [(1, 0, 0), (0, 1, 0), (0, 0, 1)],
]


def ball_volumes(n, radii):
    return sum(comb(n, j) * 2 ** j for r in radii for j in range(r + 1))


def outside_three(n, L):
    """U for every profile (x, a, b, c, d): words with at most n-L, n-L+1, n-L+2
    agreements with the first three centres. Prefix-sharing DFS over the profile tree."""
    caps = (n - L, n - L + 1, n - L + 2)
    dims = (caps[0] + 1, caps[1] + 1, caps[2] + 1)
    cells = [(i, j, k) for i in range(dims[0]) for j in range(dims[1]) for k in range(dims[2])]

    def step(state, kind):
        out = dict.fromkeys(state, 0)
        for (i, j, k), v in state.items():
            if v:
                for di, dj, dk in STEPS[kind]:
                    t = (i + di, j + dj, k + dk)
                    if t in out:
                        out[t] += v
        return out

    result = {}
    start = dict.fromkeys(cells, 0)
    start[(0, 0, 0)] = 1

    def walk(state, kind, prefix, left):
        if kind == 4:
            for _ in range(left):
                state = step(state, 4)
            result[tuple(prefix) + (left,)] = sum(state.values())
            return
        for m in range(left + 1):
            walk(state, kind + 1, prefix + [m], left - m)
            state = step(state, kind)

    walk(start, 0, [], n)
    return result


def costs(n):
    L, _, cap3, _, _, _ = INSTANCES[n]
    assert cap3 == ball_volumes(n, range(L - 3))
    u = outside_three(n, L)
    cost = {}
    for (x, a, b, c, d), val in u.items():
        cost[(x, a, b, c)] = 1 + (2 * comb(d + 3, 3) if val <= cap3 else 0)
    survivors = sum(1 for v in u.values() if v <= cap3)
    return cost, survivors


def cell_cost(n, cost, x, a, b):
    return sum(cost[(x, a, b, c)] for c in range(n - x - a - b + 1))


def row_cost(n, cost, x, a):
    return sum(cell_cost(n, cost, x, a, b) for b in range(n - x - a + 1))


def take_runs(costs_in_order, budget):
    """Cut a sequence of costs into consecutive runs of total at most `budget`; an item
    above the budget forms a run of its own. Returns [(start, length, total), ...]."""
    runs, i = [], 0
    while i < len(costs_in_order):
        i0, total = i, 0
        while i < len(costs_in_order) and (i == i0 or total + costs_in_order[i] <= budget):
            total += costs_in_order[i]
            i += 1
        runs.append((i0, i - i0, total))
    return runs


def plan_row_group(n, cost, x, budget):
    """Pieces for leading multiplicity x, in order of a:
    ('rows', a0, k, total) for a run of light rows, or ('row', a, cells) for a heavy row,
    where cells lists ('cells', b0, k, total) runs and ('leaves', b, runs) for heavy cells."""
    pieces, a = [], 0
    while a <= n - x:
        if row_cost(n, cost, x, a) > budget:
            cells, b = [], 0
            while b <= n - x - a:
                if cell_cost(n, cost, x, a, b) > budget:
                    leaf_costs = [cost[(x, a, b, c)] for c in range(n - x - a - b + 1)]
                    cells.append(("leaves", b, take_runs(leaf_costs, budget)))
                    b += 1
                else:
                    b0, total = b, 0
                    while b <= n - x - a and cell_cost(n, cost, x, a, b) <= budget \
                            and total + cell_cost(n, cost, x, a, b) <= budget:
                        total += cell_cost(n, cost, x, a, b)
                        b += 1
                    cells.append(("cells", b0, b - b0, total))
            pieces.append(("row", a, cells))
            a += 1
        else:
            a0, total = a, 0
            while a <= n - x and row_cost(n, cost, x, a) <= budget \
                    and total + row_cost(n, cost, x, a) <= budget:
                total += row_cost(n, cost, x, a)
                a += 1
            pieces.append(("rows", a0, a - a0, total))
    return pieces


def piece_rows(piece):
    """The rows `a` that a piece covers, and its estimated cost."""
    if piece[0] == "rows":
        _, a0, k, total = piece
        return a0, a0 + k, total
    _, a, cells = piece
    total = sum(c[3] if c[0] == "cells" else sum(r[2] for r in c[2]) for c in cells)
    return a, a + 1, total


def plan_modules(n, cost):
    """All pieces in order of (x, a), cut into modules of estimated cost at most the
    module budget. Each item is (x, piece, last piece of x?)."""
    budget, module_budget = INSTANCES[n][4], INSTANCES[n][5]
    modules, current, total = [], [], 0
    for x in range(n + 1):
        pieces = plan_row_group(n, cost, x, budget)
        for i, piece in enumerate(pieces):
            weight = piece_rows(piece)[2]
            if current and total + weight > module_budget:
                modules.append(current)
                current, total = [], 0
            current.append((x, piece, i == len(pieces) - 1))
            total += weight
    modules.append(current)
    return modules


def suffix(i):
    return chr(ord("A") + i)


def module_text(n, cost, index, items):
    L, beta, cap3, cap5, budget, _ = INSTANCES[n]
    args = f"{n} {L} {beta} {cap3} {cap5}"
    first = (items[0][0], piece_rows(items[0][1])[0])
    last = (items[-1][0], piece_rows(items[-1][1])[1] - 1)
    parent = ("Mathproofs.Combinatorics.TernaryTwoCentreCheck" if index == 0 else
              f"Mathproofs.Combinatorics.TernaryTwoCentreRows{n}{suffix(index - 1)}")
    out = [
        f"import {parent}",
        "",
        "/-!",
        f"# Two-centre certificate for `H({n},3)`, rows (x, a) from {first} to {last}",
        "",
        "Generated by `research/ternary-hamming-burning-12/two-centre-lean/generate_rows.py`.",
        "Every shard is checked by the kernel (`decide +kernel`). The `row_x` theorems",
        "collect the shards; `rows_x_a` carries a partial row group to the next module.",
        "-/",
        "",
        f"namespace TwoCentre.Rows{n}",
        "open TwoCentre",
        "",
    ]
    shards, heaviest = 0, 0
    a0 = piece_rows(items[0][1])[0]
    chain = f"(rowsUpTo_zero {args} {items[0][0]})" if a0 == 0 else f"rows_{items[0][0]}_{a0}"
    for x, piece, closes in items:
        if piece[0] == "rows":
            _, a0, k, total = piece
            name = f"s_{x}_{a0}"
            out.append(f"theorem {name} : checkRows {args} {x} {a0} {k} = true := by"
                       " decide +kernel")
            shards += 1
            heaviest = max(heaviest, total)
            chain = f"(@rowsUpTo_shard {args} {x} {a0} {k} {chain} {name})"
        else:
            _, a, cells = piece
            cell_chain = f"(cellsUpTo_zero {args} {x} {a})"
            for cell in cells:
                if cell[0] == "cells":
                    _, b0, k, total = cell
                    name = f"s_{x}_{a}_{b0}"
                    out.append(f"theorem {name} : checkCells {args} {x} {a} {b0} {k} = true"
                               " := by decide +kernel")
                    shards += 1
                    heaviest = max(heaviest, total)
                    cell_chain = f"(@cellsUpTo_shard {args} {x} {a} {b0} {k} {cell_chain} {name})"
                    continue
                _, b, runs = cell
                leaves = f"(leavesUpTo_zero {args} {x} {a} {b})"
                for c0, k, total in runs:
                    name = f"s_{x}_{a}_{b}_{c0}"
                    out.append(f"theorem {name} : checkLeaves {args} {x} {a} {b} {c0} {k} = true"
                               " := by decide +kernel")
                    shards += 1
                    heaviest = max(heaviest, total)
                    leaves = f"(@leavesUpTo_shard {args} {x} {a} {b} {c0} {k} {leaves} {name})"
                cell_chain = (f"(@cellsUpTo_succ {args} {x} {a} {b} {cell_chain} "
                              f"(@checkCell_of_leaves {args} {x} {a} {b} {leaves}))")
            chain = (f"(@rowsUpTo_succ {args} {x} {a} {chain} "
                     f"(@checkRow_of_cells {args} {x} {a} {cell_chain}))")
        if closes:
            out.append("")
            out.append(f"theorem row_{x} : RowsUpTo {args} {x} ({n} - {x} + 1) :=")
            out.append(f"  {chain}")
            out.append("")
            chain = f"(rowsUpTo_zero {args} {x + 1})"
    x, piece, closes = items[-1]
    if not closes:
        a_end = piece_rows(piece)[1]
        out.append("")
        out.append(f"theorem rows_{x}_{a_end} : RowsUpTo {args} {x} {a_end} :=")
        out.append(f"  {chain}")
        out.append("")
    out.append(f"end TwoCentre.Rows{n}")
    out.append("")
    return "\n".join(out), shards, heaviest


def assembly_text(n, modules):
    """The aggregator module: collect the rows and apply the two-centre criterion."""
    L, beta, cap3, cap5, _, _ = INSTANCES[n]
    args = f"{n} {L} {beta} {cap3} {cap5}"
    chain = f"(allRows_zero {args})"
    for x in range(n + 1):
        chain = f"(@allRows_succ {args} {x} {chain} row_{x})"
    return "\n".join([f"import Mathproofs.Combinatorics.TernaryTwoCentreRows{n}{suffix(modules - 1)}",
        "",
        "/-!",
        f"# No burning sequence of length {L} in `H({n},3)`",
        "",
        "Generated by `research/ternary-hamming-burning-12/two-centre-lean/generate_rows.py`.",
        "Collects the certificate rows and applies `TwoCentre.no_cover_of_rows`.",
        "-/",
        "",
        f"namespace TwoCentre.Rows{n}",
        "open TernaryCover TwoCentre PackedBox",
        "",
        f"theorem box_nodup0 : increasing (boxIdx (capsT {n} {L} 0)) = true := by decide +kernel",
        "",
        f"theorem box_nodup3 : increasing (boxIdx (capsT {n} {L} 3)) = true := by decide +kernel",
        "",
        f"theorem box_nodup4 : increasing (boxIdx (capsT {n} {L} 4)) = true := by decide +kernel",
        "",
        f"theorem digits_fit : 3^{n} < 2^{beta} - 1 := by decide +kernel",
        "",
        f"theorem capacity3 : (ballSlice {n} 0 {L - 3}).sum ≤ {cap3} := by",
        "  rw [← fastBallRow_eq_slice]",
        "  decide +kernel",
        "",
        f"theorem capacity5 : (ballSlice {n} 0 {L - 5}).sum ≤ {cap5} := by",
        "  rw [← fastBallRow_eq_slice]",
        "  decide +kernel",
        "",
        f"theorem all_rows : AllRows {args} ({n} + 1) :=",
        f"  {chain}",
        "",
        f"theorem no_cover_{L} : ¬ HasHammingBurningCover {n} {L} :=",
        f"  @no_cover_of_rows {args} (by decide) (by decide) (by decide) box_nodup0 box_nodup3",
        "    box_nodup4 digits_fit capacity3 capacity5 all_rows",
        "",
        f"end TwoCentre.Rows{n}",
        "",
    ])


def main():
    if sys.argv[1] == "--stats":
        n, x, a = (int(v) for v in sys.argv[2:5])
        cost, _ = costs(n)
        if len(sys.argv) > 5:
            print(cell_cost(n, cost, x, a, int(sys.argv[5])))
        else:
            print(row_cost(n, cost, x, a))
        return
    root = sys.argv[1]
    for n, (L, beta, cap3, cap5, budget, module_budget) in INSTANCES.items():
        assert 3 ** n < 2 ** beta - 1
        assert cap5 == ball_volumes(n, range(L - 5))
        cost, survivors = costs(n)
        print(f"n={n} L={L}: profiles={len(cost)} survivors={survivors} "
              f"total cost={sum(cost.values())}")
        modules = plan_modules(n, cost)
        rows = []
        for index, items in enumerate(modules):
            text, shards, heaviest = module_text(n, cost, index, items)
            path = os.path.join(root, "Mathproofs", "Combinatorics",
                                f"TernaryTwoCentreRows{n}{suffix(index)}.lean")
            with open(path, "w") as f:
                f.write(text)
            part = sum(piece_rows(piece)[2] for _, piece, _ in items)
            print(f"  {suffix(index)}: shards={shards} cost={part} heaviest shard={heaviest}")
            for x, piece, _ in items:
                lo, hi, _ = piece_rows(piece)
                rows.extend((x, a) for a in range(lo, hi))
        assert rows == [(x, a) for x in range(n + 1) for a in range(n - x + 1)], \
            "modules must cover every row exactly once, in order"
        path = os.path.join(root, "Mathproofs", "Combinatorics",
                            f"TernaryTwoCentreRows{n}.lean")
        with open(path, "w") as f:
            f.write(assembly_text(n, len(modules)))


if __name__ == "__main__":
    main()
