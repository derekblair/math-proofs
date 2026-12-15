import MathProofs.PooledExposure.Transcript

/-!
# Classical adaptive histories

A public deterministic decision tree after fixing the requester's coins.
Denials supply no share and duplicates take the same branch. A history
is characterized by equality on its distinct queried cells.
-/

noncomputable section
namespace PooledExposure
open Finset
open scoped Classical

inductive Tree {J : Type} (p : Plan J) (F : Type) where
  | halt
  | deny (next : Tree p F)
  | read (j : J) (i : Fin (p.n j)) (next : F → Tree p F)

namespace Tree
variable {J F : Type} {p : Plan J}

def answers (y : Shares p F) : Tree p F → List (Option F)
  | halt => []
  | deny t => none :: answers y t
  | read j i next => some (y j i) :: answers y (next (y j i))

def roster (y : Shares p F) : Tree p F → Roster p
  | halt => fun _ => ∅
  | deny t => roster y t
  | read j i next =>
    let A := roster y (next (y j i))
    Function.update A j (insert i (A j))

private lemma insert_iff (x y : Shares p F) (A : Roster p) (j : J) (i : Fin (p.n j)) :
    Agree p (Function.update A j (insert i (A j))) x y ↔
      x j i = y j i ∧ Agree p A x y := by
  constructor
  · intro h
    refine ⟨h j i (by simp), fun l a ha => h l a ?_⟩
    by_cases hl : l = j
    · subst l; simp [ha]
    · rwa [Function.update_of_ne hl]
  · rintro ⟨hi,h⟩ l a ha
    by_cases hl : l = j
    · subst l
      rw [Function.update_self] at ha
      rcases mem_insert.mp ha with rfl | ha
      · exact hi
      · exact h j a ha
    · exact h l a (by rwa [Function.update_of_ne hl] at ha)

theorem path (x y : Shares p F) (t : Tree p F) :
    answers x t = answers y t ↔ Agree p (roster y t) x y := by
  induction t with
  | halt => simp [roster, answers, Agree]
  | deny t ih => simpa [roster, answers] using ih
  | read j i next ih =>
    simp only [answers, List.cons.injEq, Option.some.injEq, roster, insert_iff]
    by_cases h : x j i = y j i
    · simp only [h, ih]
    · simp [h]

/-- For an allowed path, the probability is the product of uniform
first-reply factors, or zero if a qualified continuation is inconsistent. -/
theorem exact_history {E : Type} [Fintype J] [Field F] [Field E] [Algebra E F] [Fintype F]
    {B : ℕ} (c : Parameters p B E F) (t : Tree p F) (s : J → F) (y : Shares p F)
    (ha : charge p (roster y t) ≤ words p B) :
    (uniform (Seed p B F)).prob (fun v => answers (c.deal s v) t = answers y t) =
      if Fits p c.point s (roster y t) y then
        ((Fintype.card F : ℝ) ^ charge p (roster y t))⁻¹ else 0 := by
  simp only [path]
  exact c.transcript_mass s _ ha y

end Tree
end PooledExposure
