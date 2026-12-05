# C₆-free graphs with Δ ≤ 5 have strong clique number at most 15 (sharp)

**Status:** formally proved in Lean 4 *conditional on* the unsatisfiability of 180 explicit CNF formulas. Lean emits the CNFs itself; CaDiCaL refutes each one, and the CakeML-verified checker `cake_lpr` checks every binary LRAT proof. An independent fresh-session audit (`audit/AUDIT.md`) returned PASS-WITH-CONDITIONS with zero soundness, formalisation or certificate defects. Its conditions are the disclosures below.

## Statement

A strong clique is a set of edges that are pairwise incident or joined by an edge, i.e. pairwise at distance ≤ 2 in the line graph. **Claim:** every finite simple graph with Δ ≤ 5 and no 6-cycle has at most 15 edges in any strong clique.

**Sharpness:** the hairy K₅ attains 15. This is K₅ with one pendant edge at each vertex: 10 vertices, Δ = 5, no C₆. Lean proves this part unconditionally (`hairyK5_sharpness`).

At k = 3, Δ = 5 the value 15 equals the conjectured bound (2k−1)(Δ−k+1). Together with the Δ = 4 dossier (value 11, which exceeds the conjectured 10), this gives the exact C₆-free value for Δ = 4 and Δ = 5.

Lean (`lean/d5_batch/SoundnessC6_D5.lean`, namespace `Erdos149`):

* `c6free_strong_clique_bound_deg5_mathlib`: for every `G : SimpleGraph (Fin N)` with `G.maxDegree ≤ 5` and no `Walk.IsCycle` of length 6, and every `C` that is a strong clique via `G.lineGraph.edist ≤ 2`, `hUNSAT → C.card ≤ 15`, where `hUNSAT : ∀ p ∈ leavesD5List, ∀ σ, evalCNF σ (cnfD5 p) = false`.
* `c6free_strong_clique_bound_deg5_conditional`: the same statement in the project's own definitions.
* `hairyK5_sharpness`: unconditional.
* `cnfD5List_valid`: every emitted literal is in range.

`#print axioms`: ⊆ {`propext`, `Classical.choice`, `Quot.sound`}. There are no `sorry`, `native_decide`, `axiom`, `opaque`, `extern` or `implemented_by` anywhere.

How the 180 formulas arise:

* The proof reduces a hypothetical counterexample (|C| ≥ 16) to a sorted "profile" witness. The reduction lemmas are in `lean/d5_lemmas`.
* The witness lands in one of 59 `(n, r₀)` cells, each split into leaves.
* Each leaf's CNF encodes the existence of such a witness. The 6-cycle cut clauses are proved sound in Lean, not assumed.

## Trusted computing base for the unconditional statement

1. The Lean v4.33.1 kernel and Mathlib `0df444a3` (`lean/MATHLIB-REVISION.txt`).
2. Lean `#eval` DIMACS serialisation (`lean/d5_batch/EmitC6_D5.lean`). It calls the same `cnfD5Gen` as the proofs. The output was cross-checked byte-for-byte against an independent Python serialiser.
3. `cake_lpr` accepting the 180 binary LRAT proofs.

Outside the TCB, the audit adds corroboration from an independent encoder written from scratch (`scripts/reenc/`). It confirmed 3/3 SAT controls and refuted 18/18 sampled T = 16 leaves.

**What is not in git:**

* The 180 CNFs (34 MB). Lean regenerates them; `manifests/lean_cnf_sha256.txt` holds their hashes.
* The LRAT proofs (33 MB xz-compressed, 83 MB raw). `manifests/lean_lrat_xz_sha256.txt` holds the original proofs' hashes.
* `scripts/recertify.sh` regenerates the proofs and checks them. With `LRAT_XZ_DIR` set, it checks archived proofs instead. Original solve time was about 70 s in total.

## Provenance disclosure

`lean/base/` is the Δ = 4 development in its post-review revision: the same theorems as the Δ = 4 dossier, with minor cleanups that were re-checked in `audit/RECHECK_v2_B4.md`. `lean/base/l149/` holds five audited derivatives of an earlier in-house development: narrower imports, plus kernel-checked wrapper generalisations. The family of graphs is called G_k in the companion Part A dossier; here it appears under its working name `Hk*`. All 28 Lean sources in this dossier are byte-identical to the audited files. Their hashes match the audit's recorded input hashes.

## Layout

| Path | Content |
|---|---|
| `lean/` | 27 modules plus the emitter. `replay.sh` builds them from source, re-emits and hash-checks the 180 CNFs, and prints the axioms. |
| `manifests/` | CNF and LRAT hashes, the certificate manifest, per-leaf results (`results.jsonl`), and re-encoding manifests. |
| `scripts/` | `recertify.sh`, plus the original batch, serialiser and independent re-encoder scripts. These are evidence only and use absolute paths as run. |
| `audit/` | The independent audit, batch report, Δ = 5 lemma verification and build reports, the result write-up and its review, the prior-work survey, and the base recheck. |

## Reproduce

```bash
sha256sum -c SHA256SUMS
MATHLIB_LEAN_PATH="$(cd <project pinned to Mathlib 0df444a3> && lake env printenv LEAN_PATH)" CNF_OUT=/tmp/d5cnf lean/replay.sh
CADICAL=/path/to/cadical CAKE_LPR=/path/to/cake_lpr scripts/recertify.sh /tmp/d5cnf
```

## Scope and prior work

**Claimed:** exactly the Δ ≤ 5 bound above, conditional as stated, together with sharpness. Nothing is claimed for Δ ≥ 6. The large-Δ regime is ongoing work.

A targeted literature check (`audit/PRIOR_WORK_D5_v2.md`) found no prior statement. To our knowledge the result is new, but the search was not exhaustive and we make no priority claim.
