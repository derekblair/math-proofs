# Verified combinatorics research handoffs

These three dossiers keep the exact written claims, executable controls, and verification boundaries together. They do not claim to resolve the associated open problems.

| Dossier | Scope | Evidence |
|---|---|---|
| [Erdős #940: ordered progression counts](erdos-940/PROOF.md) | For fixed r ≥ 4, a uniform Ω_r(X/M) lower bound for **ordered** r-full representations in coprime residue classes when X ≥ C_r M^r; for r ≥ 5, no coprimality restriction. This is not a density bound for distinct sums. | Written analytic argument; Lean checks the isolated unit-lifting/local-product components only, and Python supplies finite controls. |
| [Five-cycle Ramsey upper bound](c5-ramsey/README.md) | A Lean-checked finite complete-coloring inequality and two C5-free edge bounds. The passage to the Ramsey-number inequality uses the ordinary finite-Ramsey interpretation. The improved asymptotic coefficient is not asserted optimal. | Standalone Lean proof and finite Python controls; this does not resolve Erdős #554. |
| [C19: exact 40-anchor strip repair](c19-strip-repair/PROOF.md) | A particular 40-anchor repair of a 235-word product seed has local optimum 200 and retains total size 235. | Exact certificate and replay; not a higher capacity lower bound, unrestricted upper bound, or Lean formalization. |

## Replay

Use Python 3 and Bash. The first two dossiers additionally need Lean **4.27.0** and a prebuilt Mathlib checkout at the revision recorded in each dossier. Set `LEAN_BIN` if Lean 4.27.0 is not the default `lean`.

```sh
export LEAN_BIN=lean
export MATHLIB_DIR=/path/to/pinned/mathlib4
bash erdos-940/replay.sh
bash c5-ramsey/replay.sh
bash c19-strip-repair/replay.sh
```

These standalone Lean sources are not integrated with the repository's Lean 4.34.1 default build. The fixed pin, source manifests, and finite inputs are included to support independent reproduction. No repository CI or manuscript priority is claimed.
