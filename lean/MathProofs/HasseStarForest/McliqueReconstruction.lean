import MathProofs.HasseStarForest.PartiteCard
import MathProofs.HasseStarForest.PrimeSearch
import MathProofs.HasseStarForest.ChineseRemainder

/-!
# Reconstructing the number of multicolored cliques from residues

There are at most `N ^ k` multicolored cliques (`PartiteClique.mcliqueCount_le`), the bound of
§4 of the record.  For `k` distinct primes above `N` their product exceeds `N ^ k`, so the
count is the only number below the product with its residues: it is the Chinese remainder lift
of its residues (`mcliqueCount_eq_crtLift`), and the prime search supplies such primes above
any threshold above `N`, each at most `2 ^ k` times it (`exists_primes_eq_crtLift`).
-/

namespace HasseStarForest.McliqueReconstruction

open scoped BigOperators
open PartiteClique

variable {k : ℕ} (G : PartiteGraph k)

/-- `k` primes above `N` have a product above the count. -/
theorem mcliqueCount_lt_prod (hk : 0 < k) (p : Fin k → ℕ) (hN : ∀ i, G.N < p i) :
    mcliqueCount G < ∏ i, p i := by
  refine lt_of_le_of_lt (mcliqueCount_le G) ?_
  refine lt_of_lt_of_le (Nat.pow_lt_pow_left (Nat.lt_succ_self G.N) hk.ne') ?_
  have h2 : ∏ i : Fin k, ((G.N + 1) : ℕ) = ((G.N + 1) : ℕ) ^ k := by simp
  rw [← h2]
  exact Finset.prod_le_prod (s := Finset.univ) fun i _ => Nat.succ_le_of_lt (hN i)

/-- **Reconstruction.**  The count is determined by its residues modulo `k` distinct primes
above `N`: any number below their product with these residues is the count. -/
theorem mcliqueCount_eq_of_mod (hk : 0 < k) (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hN : ∀ i, G.N < p i) {c : ℕ} (hc : c < ∏ i, p i)
    (h : ∀ i, c % p i = mcliqueCount G % p i) : c = mcliqueCount G :=
  ChineseRemainder.eq_of_modEq_of_lt_prod (ChineseRemainder.pairwise_coprime_of_primes p hp hinj)
    hc (mcliqueCount_lt_prod G hk p hN) h

/-- The count is the Chinese remainder lift of its residues. -/
theorem mcliqueCount_eq_crtLift (hk : 0 < k) (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hN : ∀ i, G.N < p i) :
    ChineseRemainder.crtLift p (fun i => mcliqueCount G % p i) hp hinj = mcliqueCount G :=
  (ChineseRemainder.eq_crtLift p (fun i => mcliqueCount G % p i) hp hinj
    (mcliqueCount_lt_prod G hk p hN) fun i => by simp).symm

/-- With the primes of the search: above any threshold above `N` there are `k` distinct
primes, each at most `2 ^ k` times the threshold, whose lift of the count's residues is the
count. -/
theorem exists_primes_eq_crtLift (hk : 0 < k) {t : ℕ} (ht : 1 ≤ t) (hN : G.N < t) :
    ∃ (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p),
      (∀ i, p i ≤ 2 ^ k * t) ∧
      ChineseRemainder.crtLift p (fun i => mcliqueCount G % p i) hp hinj = mcliqueCount G := by
  obtain ⟨p, hp, hinj, hlt, hle⟩ := HasseStarForest.PrimeSearch.exists_primes t ht k
  exact ⟨p, hp, hinj, hle,
    mcliqueCount_eq_crtLift G hk p hp hinj fun i => lt_trans hN (hlt i)⟩

end HasseStarForest.McliqueReconstruction
