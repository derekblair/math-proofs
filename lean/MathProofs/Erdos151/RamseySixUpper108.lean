import MathProofs.Erdos151.RamseyRadius108
import MathProofs.Erdos151.RamseyGoodSixPrices
import MathProofs.Erdos151.RamseyGain106

/-! At 131 edges, charge the unused degree and label capacity to a
row of length six. Each vertex outside the row sees it at least once.
The charge includes the unit at a blank of degree eight. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Short108
open Frozen Parity104 Parity103

private theorem collect (A : SimpleGraph Point) (U : Finset Point) (w : Point → ℕ)
    (hit : ∀ y ∈ univ \ U, 1 ≤ (neighborsIn A U y).card) :
    (∑ y, w y) ≤ (∑ y ∈ U, w y) + ∑ x ∈ U, ∑ y ∈ neighborsIn A univ x, w y := by
  have reverse : (∑ x ∈ U, ∑ y ∈ neighborsIn A univ x, w y) =
      ∑ y, (neighborsIn A U y).card * w y := by
    simp only [neighborsIn,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    simp_rw [show ∀ x, A.Adj x y ↔ A.Adj y x from fun x => A.adj_comm x y]
    rw [← sum_filter,sum_const,smul_eq_mul]
  have t := sum_le_sum (s := univ \ U) fun y i => Nat.le_mul_of_pos_left (w y) (hit y i)
  have bound := t.trans (sum_le_sum_of_subset (f := fun y => (neighborsIn A U y).card * w y)
    (subset_univ (univ \ U)))
  have split := sum_sdiff (f := w) (subset_univ U)
  rw [reverse]
  omega

private theorem overlaps (L : Point → Label) (a : Fin 6) :
    (row L a).card + (∑ b ∈ univ.erase a, Gain106.overlap L {b,a}) =
      ∑ x ∈ row L a, (L x).card := by
  have both (b : Fin 6) : (univ.filter fun x => ({b,a} : Label) ⊆ L x) =
      (row L a).filter fun x => b ∈ L x := by
    ext x
    simp [row,insert_subset_iff,and_comm]
  have all : (∑ b, Gain106.overlap L {b,a}) = ∑ x ∈ row L a, (L x).card := by
    unfold Gain106.overlap
    simp only [both,card_filter]
    rw [sum_comm]
    simp only [← card_filter,filter_mem_eq_inter,univ_inter]
  have own : Gain106.overlap L {a,a} = (row L a).card := by
    simp [Gain106.overlap,row]
  rwa [← add_sum_erase _ _ (mem_univ a),own] at all

/-- A vertex and its neighbors account for nine units plus its load.
The expense above two is shared across the whole graph. -/
private theorem estimate {A : SimpleGraph Point} {L : Point → Label}
    (h : Rows A L) (w : Point → ℕ) (balance : ∀ x, (L x).card + w x = 1 + loss A x)
    (x : Point) :
    (∑ y ∈ neighborsIn A univ x, (L y).card) + (∑ y ∈ neighborsIn A univ x, w y) +
      ((L x).card + w x) ≤ 11 + Radius108.expense A x := by
  have t := sum_congr (s₁ := neighborsIn A univ x) rfl fun y _ => balance y
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at t
  change _ = deg A x + load A x at t
  have e : deg A x + loss A x = 8 := by
    have cap : deg A x ≤ 8 := h.thin.deg (mem_univ x)
    change deg A x + (8 - deg A x) = 8
    omega
  rw [t,balance]
  unfold Radius108.expense
  omega

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1000000 in
theorem row_upper {X : Point → Finset Point} {L : Point → Label}
    (r : ResidualGraph 131 131 X) (ok : layerTest 9 6 30 118 134 X L false = true)
    {a : Fin 6} (six : (row L a).card = 6) :
    (∑ b ∈ univ.erase a, (links r.graph (row L a) (row L b) + Gain106.overlap L {b,a})) ≤
      16 + (∑ x, (L x).card) + ∑ y ∈ row L a, Radius108.expense r.graph y := by
  have h := of_layer r ok
  have m : mass r.graph univ = 262 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  let w := fun x => 9 - deg r.graph x - (L x).card
  have balance (x) : (L x).card + w x = 1 + loss r.graph x := by
    have cap : deg r.graph x + (L x).card ≤ 9 := h.degree x
    have top : deg r.graph x ≤ 8 := h.thin.deg (mem_univ x)
    change (L x).card + (9 - deg r.graph x - (L x).card) = 1 + (8 - deg r.graph x)
    omega
  have total := sum_congr (s₁ := univ) rfl fun x _ => balance x
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    Few107.bank h.thin m] at total
  have hit (y) (i : y ∈ univ \ row L a) : 1 ≤ (neighborsIn r.graph (row L a) y).card := by
    have miss : a ∉ L y := fun j => (mem_sdiff.mp i).2 (mem_filter.mpr ⟨mem_univ _,j⟩)
    obtain ⟨z,j,k⟩ := (Frozen.conditions ok).2.2.2.1 y a miss
    exact card_pos.mpr ⟨z,mem_neighbors.mpr ⟨mem_filter.mpr ⟨mem_univ _,k⟩,j⟩⟩
  have covered := collect r.graph (row L a) w hit
  have cost := sum_le_sum (s := row L a) fun x _ => estimate h w balance x
  simp only [sum_add_distrib,sum_const,smul_eq_mul,six] at cost
  have contacts := row_contacts r.graph L (row L a)
  rw [← add_sum_erase _ _ (mem_univ a),links_independent (h.row_ind a),zero_add] at contacts
  have shared := overlaps L a
  rw [six] at shared
  rw [sum_add_distrib,contacts]
  omega

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1000000 in
theorem upper {X : Point → Finset Point} {L : Point → Label}
    (r : ResidualGraph 131 131 X) (ok : layerTest 9 6 30 118 134 X L false = true)
    (need : ∀ y, 2 ≤ load r.graph y) {a : Fin 6} (six : (row L a).card = 6) :
    (∑ b ∈ univ.erase a, (links r.graph (row L a) (row L b) + Gain106.overlap L {b,a})) ≤
      18 + ∑ x, (L x).card := by
  have h := of_layer r ok
  have m : mass r.graph univ = 262 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  have budget := sum_le_sum_of_subset (f := Radius108.expense r.graph) (subset_univ (row L a))
  rw [Radius108.total h.thin m (fun y _ => need y)] at budget
  have := row_upper r ok six
  omega

end Erdos151.MarkSums.Short108
