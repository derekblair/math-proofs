# Exact capsule and site frontier for four nested threshold domains

[`paper.tex`](paper.tex) and [`paper.pdf`](paper.pdf) record the title result of pull
request #137 at the scope at which it is established. The verification receipt is
[`VERIFY-137.md`](../../VERIFY-137.md) at the repository root.

## Result

The setting is four credential domains:
- a secret is shared 3-of-4 among the domains (the outer scheme);
- each domain shares its piece by an independent local threshold scheme;
- each site stores at most one position of a domain.

The policy has two parts:
- **privacy** against one fully disclosed domain plus any C − 1 disclosed sites;
- **recovery** after one domain outage plus any f site outages.

For C ≥ 12 and 0 ≤ 2f ≤ C, Theorem 3.1 gives the least total number of positions for every
site budget U. For C = 64 and f = 6 (63 site disclosures, six site outages) it is:

| U | Least number of positions |
|---|---|
| below 70 | infeasible |
| 70–75 | 217 |
| 76–80 | 216 |
| 81–91 | 456 − 3U |
| 92–151 | ⌈(456 − U)/2⌉ |
| 152 and up | 152 |

In particular, 130 sites need exactly 163 positions.

## Status

**The theorem is proved in Lean 4 with Mathlib**, for the combinatorial form of the
policy (Definition 2.5): one disclosed domain plus C − 1 disclosed sites never reconstruct
three outer shares, and after one domain outage plus f site outages the surviving sites
reconstruct the other three. The headline theorem is `NestedThreshold.frontier` in
[`lean/MathProofs/NestedThreshold/Main.lean`](../../lean/MathProofs/NestedThreshold/Main.lean).
The title instance is `frontier_63_6`, with `frontier_63_6_at_130`, `unrestricted_63_6` and
`unrestricted_63_6_sites`. The scope document is
[`lean/docs/nested-threshold-site-frontier.md`](../../lean/docs/nested-threshold-site-frontier.md).

- The Lean proof uses only the standard axioms `propext`, `Classical.choice` and
  `Quot.sound`. It has no `sorry` and no `native_decide`.
- The repository's CI builds it, through `lean/Mathproofs.lean`.
- The Lean proof also gives the theorem for every C ≥ 3 (`frontier_of_two_le`).

**Modelling step (written proof).** With perfect local threshold schemes, independent
randomness and a perfect 3-of-4 outer scheme, the policy is equivalent to its combinatorial
form. This is Proposition 2.6, (i)⇔(ii), and it is not formalized. The rest of
Proposition 2.6, (ii)⇔(iii), is in Lean as `Placement.valid_iff`.

**Independent check.** An `lp_solve` model of the exact combinatorics agrees with the
theorem on every instance tried:
- U ≤ 220 at C = 64, f = 6;
- 45,936 further (C, f, U) triples.

**Not covered.** The pull request's 26 pooled-ramp documents are outside this note.

The paper makes no claim of cryptographic security, of optimality over other encodings, or
of priority.

## Build

The PDF was built offline with Tectonic 0.17.0 and its cached bundle. No TeX installation
was used or changed:

```sh
SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --keep-logs --outdir <dir> paper.tex
```

That `SOURCE_DATE_EPOCH` is 2026-12-10T00:00:00Z. With it, repeated builds are
byte-identical. `VERIFY-137.md` records the page count, the fonts and the digest.
