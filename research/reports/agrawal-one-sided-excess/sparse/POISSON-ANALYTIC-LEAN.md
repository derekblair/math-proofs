# Kernel-checked components of the analytical Poisson shortcut

These three independent replays were checked with Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. They each exited 0, and the named results have only `propext`, `Classical.choice`, and `Quot.sound` as axioms.

| Source | Verified parts | Exact input SHA-256 |
|---|---|---|
| [PoissonDensity.lean](PoissonDensity.lean) | Squared signed-root density factors at most 1 on the upper side and 9/4 on the clipped lower side, plus the lower-tail deviance at q/6 | `ff1347e2f96ba6d2543ca5d3b537723a67eba37f6731f522dce4cc40bc537ce3` |
| [PoissonLattice.lean](PoissonLattice.lean) | Telescoping lattice error for a nonnegative unimodal function times a decreasing weight | `4fae0583a803d6d31627b1645fe5213a121b5eb9d9caaedc6ac7d283b3218651` |
| [PoissonAnalyticScalars.lean](PoissonAnalyticScalars.lean) | All 34 rational cap inequalities and their real consequences, including the square root and the exponential tail envelope | `6c34826093f72bad1014359d5b40ce3c7ab817ba65edbfa74263f56c897dce4a` |

Run `lake env lean -j1 --stdin < FILE` separately for each file from a matching Mathlib project. These modules do not yet combine into the signed Poisson cap. In particular, Lean still needs the density substitution, the connection of the lattice lemma to the clipped Poisson excess, and the tail sum. The separate finite binomial census and the unrestricted Agrawal IV.2 theorem remain unverified in Lean. The [written proof of the shortcut](POISSON-ANALYTIC-CAPS.md) and its external exact scalar check are separate.
