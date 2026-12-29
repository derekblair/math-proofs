import MathProofs.DyadicRank.StoredChainGapMass
import MathProofs.DyadicRank.StoredSynthDispatch

/-! The fallback's concrete walk tape has a cubic lower bound too.
For each start and end in the outer blocks, the first free role
alone visits the full middle block. -/
noncomputable section
namespace DyadicRank.StoredChain.Gap
open Finset Tape.Formula
open Route (Input)
open Sieve.Pinned (allowed mem_allowed pairFormula middleInputs eligible circuit)
open StoredOrder (slice slice_card slice_range)
open StoredSynth (baseline baseline_spec)
variable {n m p : ℕ}

theorem pair_floor (N : Input n) (t : Fin n × Fin n) (hp : 0 < p) :
    (allowed N t.1 t.2).card ≤ (pairFormula N p t).size := by
  cases p with
  | zero => omega
  | succ j =>
    rw [pairFormula,inject]
    simp only [size,size_gather,middleInputs,sum_const,Nat.nsmul_eq_mul]
    omega

def outer (m : ℕ) :=
  (slice m 0 (Nat.zero_le _)) ×ˢ (slice m (2*m) le_rfl)

theorem outer_card (m : ℕ) : (outer m).card = m*m := by
  rw [outer,card_product,slice_card,slice_card]

theorem outer_paths {t : Fin (3*m) × Fin (3*m)} (ht : t ∈ outer m) :
    t.1 ≠ t.2 ∧ m ≤ (allowed (hostList (3*m)) t.1 t.2).card := by
  obtain ⟨hx,hy⟩ := mem_product.mp ht
  have hl := (slice_range hx).2
  have hr := (slice_range hy).1
  refine ⟨by omega,(slice_card m m (by omega)).symm.trans_le (card_le_card ?_)⟩
  intro a ha
  obtain ⟨hu,hv⟩ := slice_range ha
  rw [mem_allowed,arc,arc]
  exact ⟨by omega,by omega,Or.inl (by omega),Or.inl (by omega)⟩

theorem walk_floor (hp : 0 < p) (hm : p ≤ m) :
    m^3 ≤ (baseline (hostList (3*m)) p).code.length := by
  let N := hostList (3*m)
  have he : outer m ⊆ eligible N p := by
    intro t ht
    obtain ⟨hne,hs⟩ := outer_paths ht
    exact mem_filter.mpr ⟨mem_univ _,hne,hm.trans hs⟩
  rw [(baseline_spec _ _).2.1,circuit,size_gather]
  calc
    _ = ∑ _t ∈ outer m, m := by rw [sum_const,Nat.nsmul_eq_mul,outer_card]; ring
    _ ≤ ∑ t ∈ outer m, ((pairFormula N p t).size+1) :=
      sum_le_sum fun t ht =>
        ((outer_paths ht).2.trans (pair_floor N t hp)).trans (Nat.le_succ _)
    _ ≤ ∑ t ∈ eligible N p, ((pairFormula N p t).size+1) := sum_le_sum_of_subset he
    _ ≤ _ := Nat.le_add_left _ _

end DyadicRank.StoredChain.Gap
