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

**The theorem is a written proof, checked in full for this note.** It is not
Lean-verified end to end.

**What the Lean kernel checks.** These steps are in
`research/dossiers/nested-threshold-site-frontier/Frontier.lean` and
`AllParityEnvelope.lean`, using only standard axioms:
- the integer envelope;
- the occupancy inequalities;
- the parity floor;
- the rounding identity.

**What it does not check.** The Lean statements take the counting inequalities as
hypotheses. `VERIFY-137.md` therefore records the Lean bar as **FAIL (headline)**.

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
