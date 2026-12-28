import MathProofs.Erdos151.RamseyOppositePlaces

/-! At 126 edges, each miss costs eight units before discounting
internal edges. These prices are incompatible with the number of
places outside a five-block. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label}

theorem miss_bound (p : Five A L) {C : Finset Point} (all : ∀ y ∈ C, Miss A L y) :
    C.card ≤ 4 ∧ (mass A (triples L) ≤ 8 → C.card ≤ 2) := by
  have := five_low_mass p.rows.thin p.size (fun _ j => (mem_sixes.mp (p.sub j)).le)
  have := p.budget
  have bound : (sixes A).card ≤ 6 := p.distribution.elim (fun n => by omega) (fun b => b.six.le)
  have price (n) (lo : n ≤ C.card) :
      16*n ≤ 2*(∑ y, weight A L y * rest A L y) + n^2 := by
    obtain ⟨S,inc,size⟩ := exists_subset_card_eq lo
    have a := p.missed_cost (C := S) fun y i => all y (inc i)
    have b := LowPairs.mass_bound p.rows.thin.tf S
    rw [size] at a b
    omega
  constructor
  · by_contra! many
    have := price 5 many
    omega
  intro small
  by_contra! many
  have := price 3 many
  omega

theorem no_five_block (p : Five A L) (k : K.card = 3) (eq : block L K = triples L) :
    False := by
  have all (y) (i : y ∈ outside L K) : Miss A L y := by
    obtain ⟨n,z,d⟩ := p.off i
    rw [eq,mem_triple] at n
    rw [eq] at z
    have := p.rows.degree y
    have := p.floor y
    exact ⟨by omega,z⟩
  have := p.six
  have cost := outside_cost p.rows k (.inr (by rw [eq,p.size])) (by rw [eq]; omega)
  rw [eq] at cost
  obtain ⟨four,two⟩ := p.miss_bound all
  have := two (by omega)
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < (outside L K).card by omega)
  have := p.four_edges (all x i)
  omega

end Erdos151.MarkSums.WalkDeficit.Five
