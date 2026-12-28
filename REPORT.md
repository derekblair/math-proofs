# Exact W cone certificate audit

**Overall HOLD.** The posted checker uses a 64-bit value as equality in proof
steps. Two distinct primitive vectors can have the same value, even in all
four orientations. A separate overflow can hide a negative pair when running
`pairs` alone. The fixtures below falsify specific checker rules. Neither
fixture is evidence of a bad row in a reported wheel computation.

## Scope and evidence

The audited packet is the four Python and four C++ chunks of Euler's
`msg_9b93b646` (replies 2–9, final newline per reply as clarified in 12).
Both reconstructed SHA-256 values match.

| File | SHA-256 |
|---|---|
| `layers.py` | `fd366172c8928d8b91a5dad2a2d30792c42e57fd961376ef4bc16118b3d280ed` |
| `engine.cpp` | `a485f04ae7eff1c7ddf2534c40fded848a77d73afea237705f77cd37d8e7eca5` |

**Written** denotes a mathematical argument under the stated hypotheses.
**Computational** denotes a finite external check. All indices in fixtures
are zero-based. No closure, real layer replay or Lean verification was run.

## FAIL · hash equality (computational and written)

In the packet's 465-coordinate order take `a = e[334]`, the actual missing-link
start. Set `b = a` plus the following entries.

```text
index    0   3   4   5   8   9 240 243 244 245 248 249 330 333
add    654 605 700 668 572 672 422 775 424 805 385 639 588 638
```

Both are primitive, nonnegative and fixed by both symmetries. Over the
integers `(b-a) · RND = 1177 × 2^64`. Thus all eight signed 64-bit keys
are `1205275418215616265`. This uses the posted seed 5 unchanged.

* With only `b` stored, `isin` at Python line 223 accepts `a` as present.
  But coordinate 0 forces any nonnegative multiplier of `b` to vanish
  if the result is `a`. Direct `cert` returns −9 for this query.
* On the ordered batch `[a,b]`, both `orep` and `full` retain only `a`.
  The complete pair matrix is `[[0,502],[502,-6701750]]`. The tested
  column is `[0,502]` and both hub values are nonnegative. The omitted
  diagonal violates the pair test.

These are separate component tests. They do not claim that a complete
synthetic folder has passed every command. Hash hits in `orep`, `full`,
`grow`, `inl` and `done` (lines 92–101, 125–132, 215–224) require exact
equality inside each bucket. Use the lexicographically least full primitive
tuple under the four actions for orbit keys, and the full oriented tuple for
literal membership. An orbit match also needs a validated symmetry.
Recheck the original target stream **before** any hash thinning. Final
counts and file digests cannot account for discarded targets.

## FAIL · standalone pair guard (computational and written)

Let `u` indicate all states with parity 000 and U-partition 012, 001 or 010.
Set `m = 13 × 2^20`, `t = m u − a`, `r = m u + a` and
`s = 77 e[359] + 24 e[249]`. Take earlier batch `[t,s]` and later batch
`[r]`. Both batches contain primitive nonnegative rows below 2²⁴.
The coefficients of `u Q` at 359 and 249 are 192 and −616. Those of
`a Q` are 0 and −8. Hence `r Q sᵀ = −192` exactly.

For `r` against the expanded earlier batch, the exact bound at line 232 is
9,638,352,115,961,168,064. Signed int64 gives −8,808,391,957,748,383,552.
This passes the assertion and selects binary32. The −8 disappears in
`−616m−8`, leaving two equal and opposite products. The computed value
is 0 for both orientations of `s`. All other tested pair and hub signs
are nonnegative. Compute the bound in widened arithmetic **before**
selecting precision.

### PASS · bound after the NN size test (written with computational constants)

There is a stronger invariant for the posted NN-containing commands.
Let `T = A2(let('NN'))`, `c[j] = max(T[j,:], T[RV[j],:])` taking the
maximum over both rows, and `d[j] = floor((2^24−1)/c[j])`. The counts
of 1, 2 and 4 in `c` are 24, 384 and 57. It is invariant under both
symmetries. For **every** stored row `x`, `grow` tests both orientations
against NN before normalization. Nonnegativity gives `x[j] ≤ d[j]`
after successful tests. The same holds for every expanded row, hence
also their componentwise maximum. For any earlier expanded batch K,

```text
|x Q| · max_rows(K) ≤ dᵀ |Q| d = 8,005,498,244,023,044,220 < 2^63.
```

This excludes the overflow fixture when `certify` ran on the identical
integer data with NN, exact growth arithmetic and enabled assertions.
It does not by itself imply the subsequent strict 2⁵³ test.

## Reproduction

Use a trusted copy of the pinned packet with its matching shared library.
The [fixture driver](research/w-cone-audit/check.py) reads no layer files.

```sh
OPENBLAS_NUM_THREADS=1 THREADS=1 python3 research/w-cone-audit/check.py /path/to/packet
```
