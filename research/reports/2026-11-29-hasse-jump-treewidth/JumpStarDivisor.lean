import JumpStarRecovery
import MathProofs.HasseJump.AnchorDivCost

/-! # When does a prime divide the number of optima?

The sign, factorial, item sizes and factorial unit are all invertible.
Deciding whether a clique exists therefore needs only the zero tests
at the selected primes. This argument applies to every item ordering.
-/

namespace JumpStar
open HasseJump.AnchorOrder HasseStarForest
open HasseStarForest.CliqueNetwork HasseStarForest.PartiteClique

variable {k : ℕ} {G : PartiteGraph k} (net : Network k G)

theorem divides_iff (hU : 1 ≤ net.U) {p : ℕ} [Fact p.Prime] (hp : primeBound net < p) :
    p ∣ OracleResidue.extensionCount net.src net.dst net.d net.T p ↔
      p ∣ mcliqueCount G := by
  obtain ⟨hK,hT,_⟩ := lt_of_primeBound_lt net hp
  obtain ⟨u,_,hu,res⟩ := extensionCount_residue_zmod net hU hK hT
  have factor : (((1+2*net.m+k).factorial * (∏ e, net.d e : ℕ) : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero (factorial_ne_zero hK) (prod_d_ne_zero net (d_lt_of_prime_bound net hT))
  have sign : (((-1 : ℤ)^(4*net.m+k+1) : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_pow,Int.cast_neg,Int.cast_one]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [← ZMod.natCast_eq_zero_iff _ p,← ZMod.natCast_eq_zero_iff (mcliqueCount G) p,
    res,Int.cast_mul,Int.cast_natCast]
  simp only [mul_eq_zero,inv_ne_zero factor,hu,sign,false_or]

theorem primeBound_pos : 0 < primeBound net := by unfold primeBound; omega

variable {b : ℕ} (r : net.Item ≃ Fin b)

theorem bit_iff (hU : 1 ≤ net.U) (i : Fin k) :
    divFour.Yes (Batch.primeAt (packetFor net r) (primeBound_pos net) i) ↔
      selected k (primeBound net) i ∣ mcliqueCount G := by
  let p := selected k (primeBound net) i
  have spec := selected_spec k (primeBound_pos net)
  letI : Fact p.Prime := ⟨spec.1 i⟩
  change p ∣ HasseJump.Modulator.countTarget ((family net).lifted r p (shift net)) ↔ _
  rw [JumpStar.query_count _ _ _ r (forward_family net)]
  exact divides_iff net hU (p := p) (spec.2.2.1 i)

/-- An all-yes transcript forces the count to be zero. Conversely
zero is divisible by every selected prime. -/
theorem detect (hk : 0 < k) (hU : 1 ≤ net.U) :
    0 < mcliqueCount G ↔
      ∃ q ∈ Batch.primeList (packetFor net r) (primeBound_pos net), ¬ divFour.Yes q := by
  constructor
  · intro pos
    by_contra none
    let ps := selected k (primeBound net)
    obtain ⟨hp,inj,lo,_⟩ := selected_spec k (primeBound_pos net)
    have mods (i : Fin k) : 0 % ps i = mcliqueCount G % ps i := by
      have yes : divFour.Yes (Batch.primeAt (packetFor net r) (primeBound_pos net) i) := by
        by_contra no
        exact none ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,no⟩
      rw [Nat.zero_mod,(Nat.dvd_iff_mod_eq_zero.mp ((bit_iff net r hU i).mp yes))]
    have zero := McliqueReconstruction.mcliqueCount_eq_of_mod G hk ps hp inj
      (fun i => lt_trans (N_lt_primeBound net) (lo i))
      (c := 0) (Finset.prod_pos fun i _ => (hp i).pos) mods
    exact pos.ne' zero.symm
  · rintro ⟨q,m,no⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    apply Nat.pos_of_ne_zero
    intro zero
    exact no ((bit_iff net r hU i).mpr (by rw [zero]; exact dvd_zero _))

#check detect
#print axioms divides_iff
#print axioms primeBound_pos
#print axioms bit_iff
#print axioms detect

end JumpStar
