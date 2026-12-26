import MathProofs.Erdos151.RamseyNineCharge

/-! With five blanks and six full private groups every positive
neighbor of a positive vertex must carry the complementary triple.
At most two vertices carry any given triple. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

theorem triple_copies (h : Rows A L) (p : (once L).card = 24)
    {K : Label} (three : K.card = 3) : (cls L K).card ≤ 2 := by
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < K.card by omega)
  let U := cls L K ∪ group L a
  have same (x) (m : x ∈ U) : a ∈ L x ∧ L x ⊆ K := by
    rcases mem_union.mp m with u|u
    · rw [mem_cls.mp u]
      exact ⟨i,Subset.rfl⟩
    rw [(mem_filter.mp u).2]
    exact ⟨mem_singleton_self _,singleton_subset_iff.mpr i⟩
  have ind : Independent A U :=
    (h.row_ind a).subset fun x m => mem_filter.mpr ⟨mem_univ _,(same x m).1⟩
  have sub : U.biUnion L ⊆ K := by
    intro b m
    obtain ⟨x,u,j⟩ := mem_biUnion.mp m
    exact (same x u).2 j
  have dis : Disjoint (cls L K) (group L a) := by
    apply disjoint_left.mpr
    intro x u v
    rw [← mem_cls.mp u,(mem_filter.mp v).2,card_singleton] at three
    omega
  have n := h.marks U ind
  have := card_le_card sub
  unfold U at n
  rw [card_union_of_disjoint dis,h.private_full p] at n
  omega

theorem complement_bound (h : Rows A L) (t : (blank L).card = 5) (p : (once L).card = 24)
    (s : (∑ x, (L x).card) = 39) :
    weighted A (fun x => extra (L x).card) ≤ 40 := by
  let w := fun x => extra (L x).card
  let U := supportOf w
  have large (x) (i : x ∈ U) : 3 ≤ (L x).card := by
    have pos : 0 < (L x).card - 1 := (mem_filter.mp i).2
    have no : (L x).card ≠ 2 := by
      intro e
      have hit : x ∈ twice L := mem_filter.mpr ⟨mem_univ _,e⟩
      rw [h.five_blanks t (h.private_full p)] at hit
      exact notMem_empty _ hit
    omega
  have four (x) (i : x ∈ U) : Heavy.load A w U x ≤ 4 := by
    let K : Label := univ \ L x
    have cap : K.card ≤ 3 := by
      unfold K
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      have := large x i
      omega
    have same (y) (j : y ∈ neighborsIn A U x) : L y = K ∧ (L y).card = 3 := by
      obtain ⟨m,e⟩ := mem_neighbors.mp j
      have sub : L y ⊆ K := fun a u =>
        mem_sdiff.mpr ⟨mem_univ _,fun v => disjoint_left.mp (h.apart _ _ e) v u⟩
      have := card_le_card sub
      have := large y m
      exact ⟨eq_of_subset_of_card_le sub (by omega),by omega⟩
    have num : (neighborsIn A U x).card ≤ 2 := by
      by_contra! many
      obtain ⟨y,j⟩ := card_pos.mp (show 0 < (neighborsIn A U x).card by omega)
      have sub : neighborsIn A U x ⊆ cls L K := fun z u => mem_cls.mpr (same z u).1
      have sz : K.card = 3 := by rw [← (same y j).1]; exact (same y j).2
      exact (not_le.mpr many) ((card_le_card sub).trans (triple_copies h p sz))
    have two (y) (j : y ∈ neighborsIn A U x) : w y = 2 := by
      change (L y).card - 1 = 2
      rw [(same y j).2]
    rw [Heavy.load,sum_congr rfl two,sum_const,smul_eq_mul]
    omega
  have cost := sum_le_sum (s := U) fun x i => Nat.mul_le_mul_left (w x) (four x i)
  rw [← sum_mul] at cost
  have total : (∑ x ∈ U, w x) ≤ 10 := by
    have b := sum_le_sum_of_subset (f := w) (subset_univ U)
    have eq : (∑ x, w x) = (∑ x, (L x).card) + (blank L).card - 34 := extra_weight L
    omega
  change weighted A w ≤ 40
  rw [← Heavy.restrict_total]
  exact cost.trans (by omega)

set_option synthInstance.maxSize 2048 in
theorem no_full39 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (m : (∑ x, (X x).card) = 262)
    (t : (blank L).card = 5) (p : (once L).card = 24) (s : (∑ x, (L x).card) = 39) :
    False := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  have limit := complement_bound h t p s
  have fee := nine_vertex h (r := 10) fun _ => Or.inl rfl
  have edge := contact_bound h (covers_blanks ok)
  have lines := sum_nine ok g long s.le
  rw [g.mass_eq,m,t,p,s] at fee
  rw [g.mass_eq,m,t] at edge
  omega

end Erdos151.MarkSums
