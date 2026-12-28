import MathProofs.Erdos151.RamseyEight128Cases

/-! The degree-five case requires a cycle or a path with too many
common neighbors. At degree six the contacts force a star. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Eight128

variable {A : SimpleGraph Point} {D : Finset Point} {x : Point} {i : ℕ}

set_option maxHeartbeats 800000 in
theorem sides (h : Thin A univ 8) (size : D.card = 8)
    (low : ∀ y ∈ D, (neighborsIn A univ y).card ≤ 7) (out : x ∉ D)
    (dx : (neighborsIn A univ x).card ≤ 5+i) (one : i ≤ 1)
    (need : 38+4*i ≤ 4*(neighborsIn A D x).card + mass A D)
    (budget : 2+5*i+3*(∑ y ∈ D, SixJoined.charge A y) ≤
        4*(neighborsIn A D x).card + mass A D) : False := by
  let B := neighborsIn A D x
  let Z := D \ B
  have sb : B ⊆ D := filter_subset _ _
  have sz : Z ⊆ D := sdiff_subset
  have away : Z ⊆ dual A univ x := by
    intro y m
    exact mem_dual.mpr ⟨mem_univ _,fun e => out (e ▸ sz m),
      fun e => (mem_sdiff.mp m).2 (mem_neighbors.mpr ⟨sz m,e⟩)⟩
  have miss : x ∉ Z := fun m => out (sz m)
  have hit (y) (m : y ∈ B) : A.Adj x y := (mem_neighbors.mp m).2
  have lim (z) (m : z ∈ Z) : (neighborsIn A B z).card ≤ 2+i :=
    DoubleSides.side_common h low out dx z (sz m)
  have num : Z.card + B.card = 8 := (card_sdiff_add_card_eq_card sb).trans size
  have bd : B.card ≤ 5+i :=
    (card_le_card (filter_subset_filter _ (subset_univ D))).trans dx
  have split : (∑ z ∈ Z, SixJoined.charge A z) + (∑ z ∈ B, SixJoined.charge A z) =
      ∑ z ∈ D, SixJoined.charge A z := sum_sdiff sb
  have small : (∑ z ∈ Z, SixJoined.charge A z) ≤ Z.card * 2 := by
    have t := sum_le_sum (s := Z) fun z m =>
      show SixJoined.charge A z ≤ 2 by
        unfold SixJoined.charge
        have := low z (sz m)
        omega
    rwa [sum_const,smul_eq_mul] at t
  obtain ⟨total,inside,across,reserve,_⟩ := EightDoubles.side_costs h size low out dx
  have left := EightDoubles.charged_links h out dx sz
  have right := EightDoubles.side_moment h miss hit
  rcases cases128 num bd one total inside across reserve split left right need budget
      (mass_even A Z) small with first|second|third|fourth|fifth
  · obtain ⟨zero,five,many,dense,short⟩ := first
    exact (not_le.mpr short) (cycle (k := 2) h (by omega : (neighborsIn A univ x).card ≤ 5)
      hit away five (by omega) dense)
  · obtain ⟨zero,four,many,dense,short⟩ := second
    exact (not_le.mpr short) (cycle (k := 1) h (by omega : (neighborsIn A univ x).card ≤ 5)
      hit away four (by omega) dense)
  · obtain ⟨zero,four,dense,many,smallP⟩ := third
    have cap (z) (m : z ∈ Z) : (neighborsIn A B z).card ≤ 2 := by
      have := lim z m
      omega
    have := path h miss hit cap (by omega) four dense many
    omega
  · obtain ⟨_,four,dense,many,sharp⟩ := fourth
    have b : B.card = 4 := by omega
    obtain ⟨eq,u,_,I,sub,three,e,contacts⟩ :=
      star (k := 2) (B := B) h.tf four dense (by omega)
    obtain ⟨large,smallP⟩ := sharp eq
    have cap (z) (m : z ∈ I) : (neighborsIn A B z).card ≤ 3 := by
      have := lim z (sub m)
      omega
    rw [contacts] at large
    have := star_cost h (fun m => miss (sub m)) hit b three e cap large
    omega
  obtain ⟨_,three,dense,many⟩ := fifth
  exact three_star (B := B) h.tf three (by omega) dense
    (fun z m => by have := lim z m; omega) many

end Erdos151.MarkSums.Eight128
