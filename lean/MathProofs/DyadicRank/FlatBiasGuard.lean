import MathProofs.DyadicRank.FlatCappedPrefix

/-! A non-full port can use the same carry circuit. Bias only the
address fed to the guard. The tape and all physical moves still
start at zero, even when the guard's base is nonzero. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Cache.Slots.Deferred (cursorWidth)
variable {A B k : ℕ}

def bias (A B : ℕ) := 2^A - (B+1)

theorem bias_eq (ha : B < 2^A) : bias A B + B + 1 = 2^A := by
  unfold bias
  omega

theorem biased_guard (ha : k+B+1 = 2^A) (m c : ℕ) :
    ((reserve A k m c).1 ≠ none ↔ stop 0 m c ≤ B) ∧
      (reserve A k m c).2 = (reserve A 0 m c).2 := by
  rw [reserve_eq,reserve_eq]
  refine ⟨?_,rfl⟩
  unfold stop base
  by_cases he : k+m*cursorWidth c+c < 2^A
  · rw [ite_eq_left he]
    exact iff_of_true (fun e => by cases e) (by omega)
  · rw [ite_eq_right he]
    exact iff_of_false (fun h => h rfl) (by omega)

def biasedStep (A k : ℕ) (v : Deck) : Op → (Bool × Deck) × ℕ
  | .put w x =>
    let i := vacancy v.bits v.tape v.slots 0
    let z := total v.bits v.tape v.slots
    let j := max v.slots (i.1+1)
    let d := max v.bits (z.1+w)
    let test := reserve A k j d
    if test.1 ≠ none then
      let u := commitWord v.slots v.bits j d z.1 v.tape x
      ((true,⟨j,d,u.1.2⟩),i.2+z.2+u.2+test.2)
    else ((false,v),i.2+z.2+test.2)
  | .drop i => preflight A v (.drop i)

def biasedRun (A k : ℕ) : Deck → List Op → (Bool × Deck) × ℕ
  | a, [] => ((true,a),0)
  | a, op::os =>
    match biasedStep A k a op with
    | ((false,b),f) => ((false,b),f)
    | ((true,b),f) =>
      let u := biasedRun A k b os
      (u.1,f+u.2)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
