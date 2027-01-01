import MathProofs.HasseJump.BagLeafDual
import MathProofs.HasseJump.BagLeafDualCode

/-! # A finite list of joint tests with explicit size bounds

At each group, the only choice of a word is made on one side.
The preorder bound counts shapes, and the word bound counts choices
within each shape. The volume of each target counts its forks including
the unary positions represented with a padding child.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port
open Finset

variable {n k : ℕ} {A C : Area n} {q : Shape n} {s t : Target n}

def groupLimit (k : ℕ) := (k+2) * (2^(k+2) * 2^(k+2))

theorem groupLimit_ge (k : ℕ) : k+2 ≤ groupLimit k :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem words_card {r : ℕ} (le : r ≤ k+1) : (words r).card ≤ groupLimit k := by
  have h : r+1 ≤ k+2 := Nat.succ_le_succ le
  have p : 2^(r+1) ≤ 2^(k+2) := Nat.pow_le_pow_right (by decide) h
  exact (stage_card r (2*r+1)).trans (Nat.mul_le_mul h (Nat.mul_le_mul p p))

theorem pairs_card (k : ℕ) (q : Shape n) : (pairs k q).card ≤ groupLimit k ^ q.groups := by
  induction q with
  | pad => simp [pairs,Shape.groups]
  | tip C =>
    rw [pairs,Shape.groups,pow_one]
    split
    · refine card_image_le.trans (le_trans ?_ (groupLimit_ge k))
      rw [card_range]
      omega
    exact Nat.zero_le _
  | fork C l r il ir =>
    rw [pairs,Shape.groups,pow_succ,pow_add,Nat.mul_assoc]
    split
    · refine (card_biUnion_le_card_mul _ _ (groupLimit k ^ r.groups * groupLimit k) ?_).trans
        (Nat.mul_le_mul_right _ il)
      intro u _
      refine (card_biUnion_le_card_mul _ _ (groupLimit k) ?_).trans (Nat.mul_le_mul_right _ ir)
      intro v _
      exact card_image_le.trans (words_card (Nat.sub_le _ _))
    exact Nat.zero_le _

theorem segment_volume {w : List ℕ} (ne : w ≠ []) :
    volume (segment C s t w) = volume s + volume t + w.length := by
  induction w with
  | nil => exact (ne rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons =>
      rw [segment,volume,ih (by simp)]
      simp [volume,Nat.add_assoc]

theorem labels_volume (h : Labels k true q s) : volume s ≤ q.groups * (2*(k+1)+1) := by
  induction h with
  | pad | tip => exact Nat.zero_le _
  | @fork C l r s t w _ ne ok cap _ _ il ir =>
    have bound : w.length ≤ 2*(k+1)+1 :=
      (ok rfl).length_le (fun x m => (cap x m).trans (Nat.sub_le _ _))
    rw [segment_volume ne,Shape.groups,Nat.succ_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add il ir) bound

def probes (A : Area n) (k : ℕ) := (Shape.shapes A).biUnion (pairs k)

theorem mem_probes :
    (s,t) ∈ probes A k ↔ ∃ q ∈ Shape.shapes A, Dual k true q s t := by
  simp only [probes,mem_biUnion,mem_pairs]

theorem probes_card (A : Area n) (k : ℕ) :
    (probes A k).card ≤
      (2 * 2^A.card + 2)^(2*Shape.budget A+1) * groupLimit k ^ Shape.budget A := by
  refine (card_biUnion_le_card_mul (Shape.shapes A) (pairs k)
    (groupLimit k ^ Shape.budget A) ?_).trans (Nat.mul_le_mul_right _ (shapes_card A))
  intro p m
  obtain ⟨_,eq,ok⟩ := Shape.mem_shapes.mp m
  exact (pairs_card k p).trans (Nat.pow_le_pow_right
    ((Nat.succ_pos _).trans_le (groupLimit_ge k)) (Shape.groups_budget ok eq.le))

theorem probes_volume (m : (s,t) ∈ probes A k) :
    volume s = volume t ∧ volume s ≤ Shape.budget A * (2*(k+1)+1) := by
  obtain ⟨p,mp,h⟩ := mem_probes.mp m
  obtain ⟨_,eq,ok⟩ := Shape.mem_shapes.mp mp
  exact ⟨h.mate.same.2.2,(labels_volume h.labels).trans
    (Nat.mul_le_mul_right _ (Shape.groups_budget ok eq.le))⟩

end HasseJump.Frontier.Detour.Leaf.Port
