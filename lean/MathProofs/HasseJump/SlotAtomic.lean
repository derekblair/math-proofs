import MathProofs.HasseJump.SlotBlock

/-! # Empty and singleton instructions need no vertex identifiers

On at most one vertex there is just one weak order. All present
extrema are tied and their slots are free.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open Extrema Extrema.Program CountProgram CountProgram.Builder
open Finset Sheets SignedBags URMTreewidth
open scoped Classical
noncomputable section

def atom (X : Pins) (d : ℕ) (u : Row) : Line :=
  signedPair (1,0) (1,0) (polarity d * test u (norm X (fun _ => 0) (fun _ => True)) 0)

variable {V : Type} [DecidableEq V] {A : Finset V}

omit [DecidableEq V] in
private theorem trivial_order (tiny : A.card ≤ 1) (f g : V → ℕ) : Same A f g := by
  intro x hx y hy
  rw [card_le_one.mp tiny _ hx _ hy]
  simp

private theorem one_order (tiny : A.card ≤ 1) (F : (V → ℕ) → ℤ) :
    integral A F = polarity A.card * F (rank (compress A (fun _ => 0))) := by
  let w := compress A (fun _ => 0)
  have size : w.numLevels.val = A.card := by
    change (compress A (fun _ => 0)).numLevels.val = A.card
    rw [levels,card_image_of_injOn]
    exact fun _ ha _ hb _ => card_le_one.mp tiny _ ha _ hb
  unfold integral
  rw [sum_eq_single_of_mem w (mem_univ _) (fun a _ ne =>
    (ne (Sheets.unique (trivial_order tiny (rank a) (rank w)))).elim),Sheets.charge,size]

variable [Fintype V] [Nonempty V]

omit [DecidableEq V] [Fintype V] in
private theorem tiny_view (tiny : A.card ≤ 1) (c : V → Colour) (f : V → ℕ) :
    view A c noArcs f = norm (pins A c) (fun _ => 0) (fun _ => True) := by
  apply norm_eq
  · intro i hi j hj
    exact trivial_order tiny f (fun _ => 0) _ (witness_mem hi f) _ (witness_mem hj f)
  · intro i _
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    intro x hx
    exact ⟨fun y => by cases i.2 <;> rfl,fun y hy =>
      card_le_one.mp tiny _ (within _ _ _ hy.1) _ (within _ _ _ hx.1)⟩

theorem atom_spec {p : Plan} (base : Keeps [] p) (tiny : A.card ≤ 1)
    (c : V → Colour) (u : Row) :
    Denotes p (atom (pins A c) A.card u) (total A c noArcs (test u)) := by
  have eq (f : V → ℕ) :
      Extrema.entry A c noArcs f (test u) =
        test u (norm (pins A c) (fun _ => 0) (fun _ => True)) 0 := by
    have good : Good noArcs f := by simp [Good,noArcs,tied,OutOk,InOk]
    have z : cardRel (noArcs : Arcs V) = 0 := by simp [cardRel,arcsOf,noArcs]
    rw [Extrema.entry,ite_eq_left good,tied_eq (real_noArcs f),z,tiny_view tiny]
    simp only [polarity,pow_zero,one_mul]
  rw [total,one_order tiny,eq]
  have unit : |polarity A.card| = 1 := by simp [polarity]
  have h := signedPair_spec (constant base) (constant base)
    ((test_unit u (norm (pins A c) (fun _ => 0) (fun _ => True)) 0).scale unit)
  rw [one_mul,one_mul] at h
  exact h

end
end HasseJump.Clique.Slots.Syntax.Compiler
