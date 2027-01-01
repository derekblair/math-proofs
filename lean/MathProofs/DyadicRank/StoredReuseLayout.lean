import MathProofs.DyadicRank.StoredReuseMachine

/-! Commands are newest first. The port prefix p has ordinary pairs.
The remaining commands have four words before each result, even for a
literal. Gaps may contain unrelated allocations. -/
noncomputable section
namespace DyadicRank.StoredReuse.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream
variable {q w j r : ℕ} {b c : Bank} {p t : Code (ZMod q)} {u : Cmd (ZMod q)}

def slot (p t : Code (ZMod q)) (u : Cmd (ZMod q)) := dst u (cursor (t ++ p))

def last (p : Code (ZMod q)) : Code (ZMod q) → ℕ
  | [] => 0
  | u :: t => slot p t u

def entry (p : Code (ZMod q)) : Code (ZMod q) → ℕ → ℕ
  | [], r => r
  | u :: t, _ => entry p t (slot p t u)

def spaced (p : Code (ZMod q)) : Code (ZMod q) → Prop
  | [] => True
  | u :: t => spaced p t ∧ cursor (t ++ p) + 4 ≤ slot p t u

def left : Cmd (ZMod q) → ℕ
  | .leaf _ _ => 0
  | .gate a => a.x

def right : Cmd (ZMod q) → ℕ
  | .leaf _ _ => 0
  | .gate a => a.y

def param : Cmd (ZMod q) → ℕ
  | .leaf _ z => z.val
  | .gate a => tag a.coeff

def Head (w : ℕ) (b : Bank) (j r : ℕ) (u : Cmd (ZMod q)) :=
  get w b (j-4) = r ∧ get w b (j-3) = left u ∧
    get w b (j-2) = right u ∧ get w b (j-1) = param u

def Ready (w : ℕ) (b : Bank) (p : Code (ZMod q)) : Code (ZMod q) → ℕ → Prop
  | [], _ => True
  | u :: t, r => Ready w b p t (slot p t u) ∧ Head w b (slot p t u) r u

theorem slot_end : cursor ((u :: t) ++ p) = slot p t u + 2 := rfl

theorem last_lt (p t : Code (ZMod q)) : last p t < cursor (t ++ p) := by
  cases t with
  | nil => exact cursor_pos p
  | cons u t => rw [slot_end, last]; omega

theorem spaced.min (h : spaced p (u :: t)) : 5 ≤ slot p t u :=
  by have := cursor_pos (t ++ p); have := h.2; omega

theorem Head.keep (h : Head w b j r u) (hj : 5 ≤ j)
    (he : ∀ i, j-4 ≤ i → i < j → get w c i = get w b i) : Head w c j r u :=
  ⟨(he _ le_rfl (by omega)).trans h.1, (he _ (by omega) (by omega)).trans h.2.1,
    (he _ (by omega) (by omega)).trans h.2.2.1,
    (he _ (by omega) (by omega)).trans h.2.2.2⟩

theorem Head.turn {r' : ℕ} (h : Head w b j r u) (hj : 5 ≤ j)
    (hl : get w c (j-4) = r')
    (he : ∀ i, j-4 < i → i < j → get w c i = get w b i) : Head w c j r' u :=
  ⟨hl, (he _ (by omega) (by omega)).trans h.2.1,
    (he _ (by omega) (by omega)).trans h.2.2.1,
    (he _ (by omega) (by omega)).trans h.2.2.2⟩

theorem legal_tail (h : legal ((u :: t) ++ p)) : legal (t ++ p) := by
  cases u with
  | leaf => exact h
  | gate => exact h.1

end DyadicRank.StoredReuse.Machine
