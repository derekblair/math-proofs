# Independent cubic census

The [paper](../paper.pdf) explains the proof and its [formal boundary](../../../lean/docs/cubic-graceful.md). This directory contains a new census, separate from the original research dossier. A row gives the order in decimal and one nonnegative integer in hexadecimal. It encodes the entire graph on its used labels. Each positive difference occurs once by construction.

## Verify without the solver or any external graph files

From this directory, with a C++20 compiler supporting unsigned 128-bit integers and xz, run

```sh
set -euo pipefail
work=$(mktemp -d)
g++ -O3 -std=c++20 -Wall -Wextra -Werror verify.cpp -o "$work/verify"
xz -dc codes.txt.xz > "$work/codes.txt"
sha256sum codes.txt.xz "$work/codes.txt"
"$work/verify" < "$work/codes.txt"
```

| Input | SHA-256 |
| --- | --- |
| Compressed | `d77633412a8b6a3dde2ff1602dbf7dbb2be8d28c1fd05d7ce248ca7ae946af22` |
| Uncompressed | `36c95e0d2c09e52fc58b9227104d1714ad4bc08ee592345ec4477dbd2672352a` |

For a row with order `n`, set `m = 3*n/2`. Read the code as an integer. For each difference `d` from `m` down to 1, divide the current integer by `m-d+1`. Use remainder `a` for the edge with labels `a` and `a+d`. Continue from the quotient. The final quotient must vanish. Distinct differences prevent loops and duplicate edges, and the labels themselves give an injection into the required interval.

The verifier checks the number of vertices, all degrees and connectivity. Individualization and refinement give an exact canonical adjacency code and count its minimum leaves to obtain the automorphism order. Duplicate classes are rejected. The sum of orbit sizes must agree at each order with the count of connected labeled graphs obtained independently by a residual-degree recurrence. All arithmetic for these counts uses checked sums and products. The output must be

```text
order classes orbit_sum connected_labeled
4 1 1 1
6 2 70 70
8 5 19320 19320
10 19 11166120 11166120
12 85 11543439600 11543439600
14 509 19491385914000 19491385914000
16 4060 50233275604512000 50233275604512000
18 41301 187663723374359232000 187663723374359232000
20 510489 975937986889287117696000 975937986889287117696000
```

## Optional regeneration

The producer used the [House of Graphs connected cubic catalogue](https://houseofgraphs.org/Cubic), files `cub04.g6`, `cub06.g6`, …, `cub20.g6` under `https://houseofgraphs.org/data/cubics/`. Save these nine files together, set `data` to that directory and run

```sh
g++ -O3 -std=c++20 -Wall -Wextra -Werror produce.cpp -o "$work/produce"
cat "$data"/cub{04,06,08,10,12,14,16,18,20}.g6 | "$work/produce" > "$work/new.txt"
cmp "$work/new.txt" "$work/codes.txt"
```

Each input row is solved independently, so contiguous pieces can be processed separately and concatenated in order. The producer places 0 and the largest label on an edge, then alternates between constrained vertices and required differences. It checks the completed labels before encoding them. A different input order or choice of labelings can change the checksum. The standalone verifier establishes coverage directly from the resulting codes.

## Reproduce the Lean certificate inputs

The certificate generator uses the Python standard library. From this directory, run it into a new temporary directory and compare the results with the checked-in modules.

```sh
set -eu
out=$(mktemp -d)
python3 certificates.py "$out"
family=../../../lean/MathProofs/CubicGraceful
for order in Fourteen Sixteen Eighteen Twenty; do
  cmp "$out/$order.lean" "$family/$order.lean"
done
for order in Eighteen Twenty; do
  diff -qr "$out/$order" "$family/$order"
done
```

Use `--order 14`, `--order 16`, `--order 18` or `--order 20` to generate just one order. The generator orders the vertices by discovery from the vertex labeled zero. It combines smaller connected representatives into disconnected graphs by enumerating multisets of components. It proposes a sequence of refinements and fixed vertices for each row. Zero requests a refinement, and a positive instruction fixes the vertex one less than that instruction.

The longest list stores one integer per connected row. Its residue modulo 30 factorial gives the original graph code. Successive five-bit fields of the quotient contain the instructions offset by one, starting with the least significant field. The Lean elaborator expands these integers into candidate data. Acceptance requires kernel proofs of all row checks, the ordering of fingerprints, the weight sums and the two population bounds. The generator is optional for a Lean build.
