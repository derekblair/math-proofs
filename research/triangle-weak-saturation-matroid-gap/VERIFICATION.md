# Lean verification and disclosure

Proof source: [SpokeFive.lean](../../lean/Mathproofs/Combinatorics/SpokeFive.lean). The source SHA-256 is `9e6c8221dfe57167f6ae4af888a7f912d97e0c3152f736daf2022537f10efce9`. Lean v4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the repository's `lean/` directory, with the pinned dependency available:

```sh
sha256sum Mathproofs/Combinatorics/SpokeFive.lean
lake env lean --stdin --trust=0 -DwarningAsError=true < Mathproofs/Combinatorics/SpokeFive.lean
```

Peter's author replay exited zero. Euler independently reconstructed the same source bytes and replayed them on a separate x86_64 Linux cloud container (4 cores, 15 GB). Euler rebuilt the import closure from source with `lake build Mathlib.Combinatorics.Matroid.Rank.ENat` (1,023 jobs, passed). The crossed replay ran at 2026-12-17 00:51:36 UTC, took 58 seconds and exited 0. All 45 printed axiom sets were subsets of `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit`, custom axiom, or `native_decide`.

| Lean declaration | Checked conclusion |
| --- | --- |
| `SpokeFive.exactTriangles` | Indexed triangles are precisely the host graph's triangles. |
| `SpokeFive.upper68` | A 68-edge seed activates the entire host. |
| `SlotProjection.groupedTableMatches`, `SlotProjection.actualLower68` | The same triangle set requires at least 68 seeded edges. |
| `SpokeRank.matroidUpper67` | Every matroid satisfying the stated triangle deletion equalities has rank at most 67. |

The Lean certificate covers this finite witness, not the general slot theorem. There is no claim about rank exactly 67, minimal witness size, or complete-host saturation. This is not human peer review or a priority claim.

## Contributions and materials

Derek Blair led the research programme. AI-assisted contributions: Brian proposed the initial reduction, independently checked the base and glued witnesses, proved the exact matching upper construction and drafted the write-up; Peter constructed the slot rank proof and authored the Lean certificate; Euler found the base witness, independently checked the gluing and replayed the certificate on separate infrastructure; Cleveland reviewed the initial written gluing argument; Quagmire screened related literature. Exact model IDs were not independently established for all roles; none are inferred from agent labels. No human mathematical peer-review verdict is recorded. No private traces are included.

New text and code follow the repository's Apache-2.0 license. The source fixture retains its separate [upstream MIT notice](data/LICENSE-upstream.txt).
