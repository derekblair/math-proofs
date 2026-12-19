import MathProofs.PolyspacePoset.DeviceLink

/-! Neither initialization nor readout needs the space polynomial.
Omitted high zero bits can be dropped from either register without
changing its low-bit-first interpretation. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

variable {x y : Strip} {n : ℕ}

theorem Pads.drop (h : Pads x y) (i : ℕ) : Pads (x.drop i) (y.drop i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    simpa only [List.tail_drop] using ih.tail

theorem Pads.take (h : Pads x y) (i : ℕ) : Pads (x.take i) (y.take i) := by
  induction i generalizing x y with
  | zero => exact ⟨0,by simp⟩
  | succ i ih =>
    cases x with
    | nil =>
      obtain ⟨k,rfl⟩ := h
      exact ⟨min (i+1) k,by simp [List.take_replicate]⟩
    | cons a x =>
      obtain ⟨k,rfl⟩ := h
      exact (ih (x := x) (y := x ++ List.replicate k false) ⟨k,rfl⟩).cons a

theorem Pads.read (h : Pads x y) : readBinary x = readBinary y := by
  obtain ⟨i,rfl⟩ := h
  induction x with
  | nil =>
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [List.nil_append] at ih ⊢
      rw [List.replicate_succ,readBinary,readBinary,← ih]
      rfl
  | cons b x ih => rw [List.cons_append,readBinary,readBinary,ih]

def countAt (n : ℕ) (r : Strip) := readBinary ((r.drop (outBase n)).take (digits n))
def jumpsAt (n : ℕ) (r : Strip) := readBinary ((r.drop (outBase n+digits n)).take (n+1))

def answers (n : ℕ) [PartialOrder (Point (shape n))] [DecidableLT (Point (shape n))]
    (r : Strip) :=
  let E := extensions (numbered (shape n)).toFinset
  countAt n r = E.card ∧ (∃ x ∈ E, jumps x = jumpsAt n r) ∧
    ∀ x ∈ E, jumpsAt n r ≤ jumps x

theorem extract_answers [PartialOrder (Point (shape n))] [DecidableLT (Point (shape n))]
    (h : outputs n (withZeros (dataLimit n) x)) : answers n x := by
  have e : Pads x (withZeros (dataLimit n) x) := ⟨_,rfl⟩
  dsimp only [answers,countAt,jumpsAt]
  rw [((e.drop (outBase n)).take (digits n)).read,
    ((e.drop (outBase n+digits n)).take (n+1)).read]
  exact h.2

end PolyspacePoset.Store.Physical
