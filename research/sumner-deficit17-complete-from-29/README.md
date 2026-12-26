# Complete deficit-17 family starting at order 29

**Theorem.** For every n≥29, every oriented tree on n vertices that has a
leaf whose parent has at least n−17 incident arcs opposite in direction
to its leaf edge embeds in every tournament on 2n−3 vertices.

The prior [complete stable proof](../sumner-deficit17-stable-complete/README.md)
handles n≥33. For n=29–32:

* [Zero inward excess](ZERO-FINITE-TRANSFER.md) proves that the stable
  right-arm and grouped median certificates descend after deleting hub
  leaves, except for the explicit/checked small rosters. Cold exact host
  checks cover 12,306 literal words at host 55 (1,018,862 model
  comparisons), 12,021 at host 57 (981,725 comparisons), and 64 actual
  host-55 grouped profiles. Zero remain unresolved.
* [Incoming at 29](INCOMING-29.md), [incoming at 30](INCOMING-30.md),
  and the [independent structural audit](INDEPENDENT-AUDIT.md) close the
  positive, structural and lone high-branch cases before taking
  signed orbits. The orbit audit supplies an explicit fallback for
  additional eligible marks in the b=3 predecessor at n=29, rather
  than silently using a witness at the wrong hub. This uses the
  [verified positive transfer](../sumner-deficit17-positive-five-down/proof.md)
  and [protected-low high-inward and tail evidence](../sumner-deficit17-finite-high-inward-and-structural-tail/README.md).
* [Independent exact signed-orbit enumeration](signed-orbits.py) verifies
  all corrections to the count, including distinct marked centers.
  The geometric embedding does not rely on deriving the census count.

| tree order n | qualifying classes up to reversal |
|---:|---:|
| 29 | 29,261,247,988 |
| 30 | 29,261,249,530 |
| 31 | 29,261,249,763 |
| 32 | 29,261,249,797 |
| each n≥33 | 29,261,249,800 |

## Reproduction

Check `sha256sum -c SOURCE.sha256`, and run `python3 -B signed-orbits.py`
and `python3 -B incoming-arithmetic.py` against the bundled logs. Use the
[pinned stable source and outputs](../sumner-deficit17-stable-zero-excess/README.md)
to regenerate the exact group/literal inputs. In the commands below
`stable` is the extracted source directory with those outputs.

```sh
node zero-host55-groups.js stable
node --max-old-space-size=3000 zero-finite-literals.js stable/literal63.js stable/LITERALS.ndjson 29
node --max-old-space-size=3000 zero-finite-literals.js stable/literal63.js stable/LITERALS.ndjson 30
```

No claim is made for n≤28, unrestricted Sumner, literature priority, or
end-to-end Lean verification. Prior Lean component lemmas do not
formalize this full result.
