import MathProofs.HasseJump.ExpressionCutTable
import MathProofs.HasseJump.ScheduleSearch

/-! # Two minima over partitions

Charge single nodes or charge siblings together. Reserve a colour
for an empty expression only after minimizing over partitions.
-/

namespace HasseJump.Clique.Search.Cuts
open Finset
open Frontier.Transfer.Traversal (seek seek_spec)

variable {V : Type} [DecidableEq V] [Fintype V]
  (G : V → V → Prop) [DecidableRel G]

theorem trivial_plan (S : Finset V) : Plan G S.card S.card S := by
  induction S using Finset.induction_on with
  | empty => exact .base (by simp) (load_le G _)
  | @insert x S hx ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · exact .base (by simp) (load_le G _)
    have sep : Disjoint ({x} : Finset V) S := by simp [hx]
    rw [← singleton_union]
    have size := card_union_of_disjoint sep
    have l : ({x} : Finset V).card ≤ ({x} ∪ S).card := by omega
    have r : S.card ≤ ({x} ∪ S).card := by omega
    exact .split (.base (by simp) ((load_le G _).trans l)) (ih.mono r r)
      (singleton_nonempty x) ne sep (load_le G _)
      ((Nat.add_le_add (load_le G _) (load_le G _)).trans_eq size.symm)

def single := seek (fun i => test G i (i+i)) (Fintype.card V) 0

def paired := max 1 (seek (fun i => test G i i) (Fintype.card V) 0)

private theorem scan (f : ℕ → ℕ) (mono : Monotone f) (big : ∀ i, i ≤ f i) (j : ℕ) :
    seek (fun i => test G i (f i)) (Fintype.card V) 0 ≤ j ↔ Plan G j (f j) univ := by
  let n := Fintype.card V
  have top : Plan G n n univ := by simpa only [card_univ] using trivial_plan G univ
  have h := seek_spec (fun i => test G i (f i)) n 0 n (Nat.zero_le _) (by omega)
    (test_iff.mpr (top.mono le_rfl (big n)))
  constructor
  · intro le
    exact (test_iff.mp h.2).mono le (mono le)
  · intro p
    by_cases e : j ≤ n
    · exact (seek_spec (fun i => test G i (f i)) n 0 j (Nat.zero_le _) (by omega)
        (test_iff.mpr p)).1
    exact h.1.trans (by omega)

theorem single_spec (j : ℕ) : single G ≤ j ↔ Plan G j (j+j) univ :=
  scan G (fun i => i+i) (fun _ _ h => Nat.add_le_add h h) (fun _ => Nat.le_add_right _ _) j

theorem paired_spec (j : ℕ) : paired G ≤ j ↔ 0 < j ∧ Plan G j j univ := by
  rw [paired,max_le_iff]
  exact and_congr Iff.rfl (scan G id monotone_id (fun _ => le_rfl) j)

theorem paired_le : paired G ≤ max 1 (single G + single G) := by
  have h := (single_spec G _).mp le_rfl
  have le := le_max_right 1 (single G + single G)
  exact (paired_spec G _).mpr ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),h.mono ((Nat.le_add_right _ _).trans le) le⟩

theorem paired_size : paired G ≤ max 1 (Fintype.card V) := by
  have le : (univ : Finset V).card ≤ max 1 (Fintype.card V) := by
    rw [card_univ]
    exact le_max_right _ _
  exact (paired_spec G _).mpr ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),(trivial_plan G univ).mono le le⟩

variable {G} {d : Bool}

theorem minimum_iff (irr : ∀ x, ¬ G x x) (sym : d = false → ∀ x y, G x y → G y x)
    (j : ℕ) : paired G ≤ j ↔ Admissible d G j :=
  (paired_spec G j).trans (exact_iff irr sym).symm

theorem witness (irr : ∀ x, ¬ G x x) (sym : d = false → ∀ x y, G x y → G y x) :
    ∃ t : Term V (Fin (paired G)), t.Presents d G ∧ Separated t ∧
      t.nodes ≤ cost (paired G) (Fintype.card V) := by
  obtain ⟨pos,p⟩ := (paired_spec G _).mp le_rfl
  exact p.present pos irr sym

end HasseJump.Clique.Search.Cuts
