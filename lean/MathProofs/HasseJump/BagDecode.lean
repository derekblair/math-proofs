import MathProofs.HasseJump.BagTape

/-! # Reading numerical bags back into the vertex type

Reject an out-of-range entry anywhere in the tape, including in a
non-root bag. No default vertex is needed for the empty order.
-/

namespace HasseJump.Frontier.BagTree

def indices (n : ℕ) : List ℕ → Option (List (Fin n))
  | [] => some []
  | i :: b =>
    if h : i < n then (indices n b).map (List.cons ⟨i,h⟩) else none

variable {n : ℕ}

theorem indices_map (b : List (Fin n)) : indices n (b.map Fin.val) = some b := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    rw [List.map_cons,indices,dif_pos x.isLt,ih] <;> rfl

theorem indices_iff (b : List ℕ) (v : List (Fin n)) :
    indices n b = some v ↔ b = v.map Fin.val := by
  refine ⟨?_,fun h => h.symm ▸ indices_map v⟩
  induction b generalizing v with
  | nil =>
    intro h
    have e : [] = v := Option.some.inj h
    rw [← e] <;> rfl
  | cons i b ih =>
    rw [indices]
    by_cases hi : i < n
    · rw [dif_pos hi]
      intro h
      obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.map_cons,ih w hw] <;> rfl
    · rw [dif_neg hi]
      intro h
      cases h

def restore (n : ℕ) : BagTree ℕ → Option (BagTree (Fin n))
  | .tip b => (indices n b).map BagTree.tip
  | .fork b l r => (indices n b).bind fun v =>
      (restore n l).bind fun a => (restore n r).map (BagTree.fork v a)

theorem restore_number (T : BagTree (Fin n)) :
    restore n (number Fin.val T) = some T := by
  induction T with
  | tip b => rw [number,restore,indices_map] <;> rfl
  | fork b l r il ir =>
    simp only [number,restore,indices_map,il,ir] <;> rfl

private theorem through {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : x.bind f = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a,rfl,h⟩

theorem restore_iff (U : BagTree ℕ) (T : BagTree (Fin n)) :
    restore n U = some T ↔ U = number Fin.val T := by
  refine ⟨?_,fun h => h.symm ▸ restore_number T⟩
  induction U generalizing T with
  | tip b =>
    rw [restore]
    intro h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [number,(indices_iff _ _).mp hv]
  | fork b l r il ir =>
    rw [restore]
    intro h
    obtain ⟨v,hv,hl⟩ := through h
    obtain ⟨a,ha,hr⟩ := through hl
    obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [number,(indices_iff _ _).mp hv,il a ha,ir c hc]

def readFin (n : ℕ) (w : Tape) := (read w).bind (restore n)

/-- Both the stack shape and every index have to match. -/
theorem readFin_iff (w : Tape) (T : BagTree (Fin n)) :
    readFin n w = some T ↔ w = write Fin.val T := by
  constructor
  · intro h
    obtain ⟨U,hu,ht⟩ := through (x := read w) (f := restore n) h
    rw [(restore_iff _ _).mp ht] at hu
    exact ((read_iff _ _).mp hu).trans ((read_iff _ _).mp (read_write Fin.val T)).symm
  · rintro rfl
    rw [readFin,read_write]
    exact restore_number T

theorem write_injective (n : ℕ) :
    Function.Injective (write (V := Fin n) Fin.val) := by
  intro T U eq
  have h := (readFin_iff (write Fin.val T) U).mpr eq
  exact Option.some.inj (((readFin_iff (write Fin.val T) T).mpr rfl).symm.trans h)

end HasseJump.Frontier.BagTree
