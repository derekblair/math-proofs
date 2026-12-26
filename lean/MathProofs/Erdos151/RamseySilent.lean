import MathProofs.Erdos151.RamseyContactTests

/-! A double with no neighbor among the blanks lowers the independence
bound on two private groups and all blanks. Reserve a third row to
control doubles avoiding that row. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {z : Fin 34}

def Frozen.Silent (A : SimpleGraph (Fin 34)) (L : Fin 34 → Finset (Fin 6)) (z : Fin 34) : Prop :=
  (neighborsIn A (blank L) z).card = 0

theorem Frozen.Rows.silent_cost (h : Rows A L) (ne : a ≠ b) (lab : L z = {a,b})
    (no : Silent A L z) :
    (blank L).card + (group L a).card + (group L b).card ≤ 13 ∧
    (blank L).card * ((blank L).card + (group L a).card + (group L b).card - 9) ≤
      mass A (blank L) + links A (blank L) (group L a) + links A (blank L) (group L b) := by
  have r := h.lower ne lab (Subset.refl _) (fun x m e =>
    (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp no)) ⟨x,mem_neighbors.mpr ⟨m,e⟩⟩)
  have d := disjoint_union_right.mpr ⟨blank_disjoint L a,blank_disjoint L b⟩
  have ab := groups_disjoint (L := L) ne
  have size := (edge_bounds 4 (by decide) r).1
  rw [card_union_of_disjoint d,card_union_of_disjoint ab] at size
  change _ < 14 at size
  have each (x) (m : x ∈ blank L) :
      (blank L).card + (group L a).card + (group L b).card - 9 ≤
        (neighborsIn A (blank L ∪ (group L a ∪ group L b)) x).card := by
    have u := mem_union_left (group L a ∪ group L b) m
    have := (r.away u).excludes (ramsey_four _)
    have q := dual_size (G := A) u
    rw [card_union_of_disjoint d,card_union_of_disjoint ab] at q
    omega
  have sum := sum_le_sum each
  rw [sum_const,smul_eq_mul] at sum
  change _ ≤ links A (blank L) _ at sum
  rw [links_split d,links_split ab,links_self,← add_assoc] at sum
  exact ⟨by omega,sum⟩

theorem Frozen.Rows.other_groups (h : Rows A L) (ne : a ≠ b) (u v : ℕ)
    (line : ∀ i, u * (group L i).card ≤ links A (blank L) (group L i) + v) :
    mass A (blank L) + links A (blank L) (group L a) + links A (blank L) (group L b) +
      u * (once L).card + links A (blank L) (twice L) ≤
        (blank L).card * 8 + u * ((group L a).card + (group L b).card) + 4 * v := by
  have bm : b ∈ univ.erase a := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have t := sum_le_sum (s := (univ.erase a).erase b) fun i _ => line i
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem bm,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at t
  have bd := h.blank_space
  rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ bm] at bd
  rw [Frozen.private_total,← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ bm,
    mul_add,mul_add,mul_add]
  omega

theorem Frozen.Rows.other_rows (h : Rows A L) (c : CoversBlanks A L)
    (ne : a ≠ b) (aw : a ≠ w) (bw : b ≠ w) (u v : ℕ)
    (line : ∀ i, u * (group L i).card ≤ links A (blank L) (group L i) + v) :
    mass A (blank L) + links A (blank L) (group L a) + links A (blank L) (group L b) +
      u * (once L).card + links A (offRow L w) (blank L) + (blank L).card ≤
        (blank L).card * 8 + u * ((group L a).card + (group L b).card + (group L w).card) +
          3 * v := by
  have am : a ∈ univ.erase w := mem_erase.mpr ⟨aw,mem_univ _⟩
  have bm : b ∈ (univ.erase w).erase a :=
    mem_erase.mpr ⟨ne.symm,mem_erase.mpr ⟨bw,mem_univ _⟩⟩
  have t := sum_le_sum (s := ((univ.erase w).erase a).erase b) fun i _ => line i
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem bm,
    card_erase_of_mem am,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at t
  have bd := h.reserved_off c w
  rw [← add_sum_erase _ _ am,← add_sum_erase _ _ bm] at bd
  rw [Frozen.private_total,← add_sum_erase _ _ (mem_univ w),← add_sum_erase _ _ am,
    ← add_sum_erase _ _ bm]
  simp only [mul_add]
  omega

theorem Frozen.all_hits (all : ∀ z ∈ twice L, ¬ Silent A L z) :
    (twice L).card ≤ links A (blank L) (twice L) := by
  have hit (z) (m : z ∈ twice L) : 1 ≤ (neighborsIn A (blank L) z).card :=
    Nat.one_le_iff_ne_zero.mpr (all z m)
  have t := sum_le_sum hit
  rw [sum_const,smul_eq_mul,mul_one] at t
  rw [links_flip]
  exact t

end Erdos151
