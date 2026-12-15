# Lean certificates for Claim cl:excl

These tools produce the data that
`lean/MathProofs/ErdosGyarfas/Doubling/` uses to prove Claim cl:excl of
`preprints/erdos-gyarfas-doubling-density-December-9-2026/` in Lean, by
kernel evaluation. That proof feeds the title bound (`EGDoubling.cubic_count`).

**Nothing in this folder is trusted.** `gen.cc` is an untrusted oracle.
Its isomorphism tests, canonical forms and path searches are re-checked by
the Lean kernel, one record at a time: `EGDoubling.Cert.groupOK` in
`Doubling/Kernel.lean`, evaluated by `decide +kernel`. Soundness of that
check is `EGDoubling.covered_step` in `Doubling/Sound.lean`. A wrong record
makes a kernel evaluation return `false`, and the module fails to compile.

The search programs elsewhere in `research/eg-doubling-density/`
(`count*.cc`, `replay.py`) are not used by the Lean proof. The Lean proof
also does not use their order-quotient restriction: the certificates
enumerate every ordering in which each vertex has at most two earlier
neighbours.

## What is certified

Fix `(K, D)`. An *ordered graph* on `j` vertices is a symmetric irreflexive
relation `E` on `{0, …, j-1}` in which every vertex has at most two smaller
neighbours (`EGDoubling.Valid`). Its *deficit* is
`∑_v (2 - #smaller neighbours of v)` (`EGDoubling.deficit`), which equals
`2j - #edges`. `EGDoubling.CFree` means "no cycle of length 4 or 8".

For `j = 0, …, K`, `gen.cc` lists representatives `R_j` of all
ordered-graph isomorphism classes with `CFree` and deficit at most `D`. For
each representative and each way of attaching vertex `j` it writes one of
three records:

- **Two earlier neighbours `a < b` with a common neighbour.** A 4-cycle
  closes. Nothing is stored; the kernel re-checks the common neighbour.
- **Two earlier neighbours joined by a path of length 6.** An 8-cycle
  closes. The five inner vertices are stored and checked.
- **Otherwise.** The record holds the index `t` of a representative in
  `R_{j+1}` and a relabelling `τ`. The kernel checks that `τ` is injective,
  that it maps every edge of `R_{j+1}[t]` to an edge of the extension, and
  that the deficits agree.

The keys "one earlier neighbour" and "no earlier neighbour" cost 1 and 2.
They are generated only while the deficit stays at most `D`. Since
`R_K` is empty, `EGDoubling.covered_final` gives the result: every `CFree`
ordered graph on `K` vertices has deficit greater than `D`. Its name is
`EGDoubling.K<K>D<D>.bound`.

| `(K, D)` | representatives per level `j = 0, …, K` | total | 8-cycle paths | embeddings | 4-cycle skips |
|---|---|---:|---:|---:|---:|
| (2, 2) | 1 1 0 | 2 | 0 | 1 | 0 |
| (6, 4) | 1 1 2 2 1 1 0 | 8 | 0 | 13 | 19 |
| (9, 5) | 1 1 2 3 4 5 4 5 2 0 | 27 | 25 | 80 | 225 |
| (11, 6) | 1 1 2 4 6 10 15 22 28 33 14 0 | 136 | 714 | 608 | 2255 |
| (14, 7) | 1 1 2 4 7 14 27 52 98 192 278 245 94 10 0 | 1025 | 14220 | 5427 | 25694 |
| (16, 8) | 1 1 2 4 8 16 35 81 185 465 1078 2033 2515 1939 852 168 0 | 9383 | 244648 | 56089 | 306382 |

## Files

- `gen.cc`: the generator. `gen K D out.txt` writes a text certificate
  with the header `eg-doubling-lean-cert v1`, followed by lines `N j count`,
  `R j blocks…` and `C j blocks…` (hexadecimal naturals). The bit layout is
  documented at the top of the file and decoded by
  `EGDoubling.Cert.slotAt` and `EGDoubling.Cert.groupLoop`.
- `emit.py`: writes the Lean modules for one certificate. Small cases go
  in one module, `Doubling/K<K>D<D>.lean`. With `--split`, the case goes in
  `Doubling/K16D8/{Reps,Low,L10,…,L15}.lean` plus the assembly
  `Doubling/K16D8.lean`. Each theorem `chk<j>_<c>` evaluates `groupOK` on 32
  groups of eight representatives. Together with `set_option Elab.async false`,
  this keeps every module build under 3.5 GiB; the largest level takes under a
  minute (`VERIFY-291.md`, section 0.4).

## Regenerating

From this folder:

```
g++ -O2 -std=c++20 gen.cc -o gen
for kd in "2 2" "6 4" "9 5" "11 6" "14 7" "16 8"; do set -- $kd; ./gen $1 $2 K$1D$2.txt; done
OUT=../../../lean/MathProofs/ErdosGyarfas/Doubling
for n in K2D2 K6D4 K9D5 K11D6 K14D7; do python3 -I emit.py $n.txt $n $OUT; done
python3 -I emit.py K16D8.txt K16D8 $OUT --split
```

With GCC 16.2.1, `-O2` and `-O3 -march=native` both give these certificate
files:

```
0970e7a76f85e429d2f3341916d16abceeee0ae165e6c798509ba8644ef38ecb  K2D2.txt
7b1f9131d723c94b8a32d0d3546e48bf776fcf46d82d54c0fd4df58878fc89f0  K6D4.txt
ac51acdd40dc3cc79f4967efba08ba01fb4e08b251d3b4ef9eccc97807d50945  K9D5.txt
35886bbbdd0f4be22fd79e0088a5c09ef39d8ac78c8f435c9872deb359293a3b  K11D6.txt
886e4c57172c944336d9a44af49793cffb8d350a0eb4f45af648af19c9222d9a  K14D7.txt
23f3f14ffab9f763b39792e157069ad706317947ee2baeebb30a5316f3851bf7  K16D8.txt
```

`emit.py` then reproduces the committed Lean modules byte for byte. The
`(16, 8)` generation takes about one second. The text files are not
committed, because the Lean modules contain the same data.
