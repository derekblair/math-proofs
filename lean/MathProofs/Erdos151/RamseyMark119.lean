import MathProofs.Erdos151.RamseyDualCuts

/-! Delete a mark above a regular 119-edge residual. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}

/-- The exact cost of deleting a mark gives all three lines of §88. -/
theorem Frozen.mark119 (ok : layerTest 9 6 30 118 134 X L false = true)
    (total : (∑ i, (X i).card) = 238) (a : Fin 6) :
    ((row L a).card = 6 → 44 ≤ (∑ i, (L i).card) + (group L a).card) ∧
    ((row L a).card = 7 → 42 ≤ (∑ i, (L i).card) + (group L a).card) ∧
    ((row L a).card = 8 → 42 ≤ (∑ i, (L i).card) + (group L a).card) := by
  let r := residual_of_layer ok
  let v : Fin 34 ⊕ Option (Fin 6) := Sum.inr (some a)
  have h := rebuild_thin ok r
  have reg := r.at119.2 total
  have each (x) (u : x ∈ row L a) :
      (X x).card + (L x).card + (if x ∈ group L a then 1 else 0) = 9 := by
    have ax := (mem_filter.mp u).2
    have nz := card_pos.mpr (show (L x).Nonempty from ⟨a,ax⟩)
    have bd := (conditions ok).1 x
    rw [reg x] at bd ⊢
    split_ifs with single
    · rw [(mem_filter.mp single).2,card_singleton]
    · have two : (L x).card ≠ 1 := by
        intro one
        obtain ⟨b,hb⟩ := card_eq_one.mp one
        rw [hb,mem_singleton] at ax
        exact single (mem_filter.mpr ⟨mem_univ _,ax.symm ▸ hb⟩)
      omega
  have sub : group L a ⊆ row L a := by
    intro x u
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u).2 ▸ mem_singleton_self a⟩
  have count := sum_congr (s₁ := row L a) rfl each
  rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,smul_eq_mul] at count
  have split := h.mass_split (mem_univ v)
  change mass (rebuild r L) (dual (rebuild r L) univ v) +
    2 * rowsum (rebuild r L) univ (Sum.inr (some a)) = _ at split
  rw [opposite_sum,root_mass r h,total] at split
  have size := dual_size (G := rebuild r L) (mem_univ v)
  have deg := mark_degree r L a
  change (neighborsIn (rebuild r L) univ v).card = _ at deg
  have order : (univ : Finset (Fin 34 ⊕ Option (Fin 6))).card = 41 := by simp
  have away := h.away (mem_univ v)
  have lower := (edge_bounds 8 (by decide) away).2
  refine ⟨fun six => ?_,fun seven => ?_,fun eight => ?_⟩
  · have := away.edges33 (by omega)
    omega
  · rw [show (dual (rebuild r L) univ v).card = 32 by omega] at lower
    change 196 ≤ _ at lower
    omega
  · rw [show (dual (rebuild r L) univ v).card = 31 by omega] at lower
    change 178 ≤ _ at lower
    omega

theorem Frozen.incidence119 (ok : layerTest 9 6 30 118 134 X L false = true)
    (total : (∑ i, (X i).card) = 238) (long : ∀ a, 6 ≤ (row L a).card) :
    40 ≤ ∑ i, (L i).card := by
  by_contra! small
  have short : ∃ a, (row L a).card = 6 := by
    by_contra! none
    have t := sum_le_sum (s := univ) fun a _ =>
      (show 7 ≤ (row L a).card by have := long a; have := none a; omega)
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_rows] at t
    omega
  obtain ⟨a,six⟩ := short
  have := (mark119 ok total a).1 six
  have := (of_layer (residual_of_layer ok) ok).private_cap a
  omega

end Erdos151
