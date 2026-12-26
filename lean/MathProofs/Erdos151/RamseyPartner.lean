import MathProofs.Erdos151.RamseySilent

/-! An unhit pair of marks with twelve vertices in its two private
groups and the blank set forces twenty edges there. Account for
these edges separately at the smaller group. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {z : Fin 34}

theorem Frozen.Rows.twelve_edges (h : Rows A L) (ne : a ≠ b) (lab : L z = {a,b})
    (no : Silent A L z) (sz : (blank L).card + ((group L a).card + (group L b).card) = 12) :
    40 ≤ mass A (blank L) + 2 * (links A (blank L) (group L a) +
      links A (blank L) (group L b) + links A (group L a) (group L b)) := by
  have r := h.lower ne lab (Subset.refl _) (fun x m e =>
    (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp no)) ⟨x,mem_neighbors.mpr ⟨m,e⟩⟩)
  have d := disjoint_union_right.mpr ⟨blank_disjoint L a,blank_disjoint L b⟩
  have ab := groups_disjoint (L := L) ne
  have low := (edge_bounds 4 (by decide) r).2
  rw [card_union_of_disjoint d,card_union_of_disjoint ab,sz] at low
  change 40 ≤ _ at low
  have aa := links_independent (h.private_part a).2
  have bb := links_independent (h.private_part b).2
  rw [links_join d,links_join ab,← links_self A (group L a),← links_self A (group L b),
    aa,bb,links_split ab] at low
  omega

theorem Frozen.Rows.group_space (h : Rows A L) (w : Fin 6) :
    links A (blank L) (group L w) + (∑ i ∈ univ.erase w, links A (group L w) (group L i)) ≤
      (group L w).card * 8 := by
  have d := (disjoint_union_left.mp (parts L).2).1
  have t := links_mono (G := A) (U := group L w) (subset_univ (blank L ∪ once L))
  rw [links_add d,once,links_groups (group_partition L),links_flip A univ,
    ← add_sum_erase _ _ (mem_univ w),links_independent (h.private_part w).2,zero_add] at t
  have u := sum_le_sum (s := group L w) fun x _ => h.thin.deg (mem_univ x)
  rw [sum_const,smul_eq_mul] at u
  simp_rw [links_flip A (group L w) (group L _)]
  exact t.trans u

def Frozen.partners (A : SimpleGraph (Fin 34)) (L : Fin 34 → Finset (Fin 6)) (w : Fin 6) :=
  (univ.erase w).filter fun a => ∃ z, L z = {w,a} ∧ Silent A L z

theorem Frozen.Rows.partner_count (h : Rows A L) (f : oneSmall L w)
    (meet : ∀ z ∈ twice L, Silent A L z → w ∈ L z) :
    (twice L).card ≤ (partners A L w).card + links A (blank L) (twice L) := by
  let T := (twice L).filter (Silent A L)
  have cost (x) (_ : x ∈ twice L) : 1 ≤ (if Silent A L x then 1 else 0) +
      (neighborsIn A (blank L) x).card := by
    unfold Silent
    split <;> omega
  have sum := sum_le_sum cost
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,mul_one] at sum
  have witness (x) (m : x ∈ T) : ∃ a ∈ partners A L w, L x = {w,a} := by
    obtain ⟨v,no⟩ := mem_filter.mp m
    have u := meet x v no
    obtain ⟨a,e⟩ := card_eq_one.mp (show ((L x).erase w).card = 1 by
      rw [card_erase_of_mem u,(mem_filter.mp v).2])
    have lab : L x = {w,a} := by rw [← e,insert_erase u]
    have aw : a ≠ w := by
      rintro rfl
      have := (mem_filter.mp v).2
      rw [lab,pair_eq_singleton,card_singleton] at this
      omega
    exact ⟨a,mem_filter.mpr ⟨mem_erase.mpr ⟨aw,mem_univ _⟩,x,lab,no⟩,lab⟩
  choose! g mem eq using witness
  have inj : Set.InjOn g ↑T := by
    intro x u y v same
    by_contra ne
    have e : L x = L y := by rw [eq x u,eq y v,same]
    have a := (mem_erase.mp (mem_filter.mp (mem x u)).1).1
    have t := h.duplicate ne e (mem_filter.mp (mem_filter.mp u).1).2
      (show g x ∈ L x by rw [eq x u]; simp)
    rw [f.2 _ a] at t
    omega
  have le := card_le_card (show T.image g ⊆ partners A L w from image_subset_iff.mpr mem)
  rw [card_image_of_injOn inj] at le
  rw [links_flip]
  exact sum.trans (Nat.add_le_add_right le _)

end Erdos151
