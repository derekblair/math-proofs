import MathProofs.DyadicRank.FlatInPlaceHistory

/-! The fixed port takes the same surveys, then tests the span
before committing the edit. A failing command returns the original
state and charges just its two surveys. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
open Online (State)
variable {v : State} {t : Demand} {w : ℕ}

def attempt (v : State) : Op → (Bool × State) × ℕ
  | .put w x =>
    let p := survey v w
    if 0 < w ∧ stop 0 p.slots p.bits ≤ v.data.size then
      let u := issue v p x
      ((true,u.1.2),u.2.1)
    else ((false,v),p.probes)
  | .drop i =>
    let u := edit v (.drop i)
    ((true,u.1.2),u.2.1)

theorem rejected (v : State) (x : Word w)
    (h : ¬(0 < w ∧ stop 0 (survey v w).slots (survey v w).bits ≤ v.data.size)) :
    attempt v (.put w x) = ((false,v),(survey v w).probes) := by
  simp only [attempt,ite_eq_right h]

theorem Valid.attempt_eq (h : Valid v t) (op : Op) (ho : positive [op]) :
    let r := edit v op
    let f := attempt v op
    (f.1.1 = true ↔ span r.1.2 ≤ v.data.size) ∧
      (f.1.1 = true → f.1.2 = r.1.2 ∧ f.2 = r.2.1) := by
  cases op with
  | drop i =>
    obtain ⟨_,g,_⟩ := h
    exact ⟨iff_of_true rfl g.space,fun _ => ⟨rfl,rfl⟩⟩
  | put w x =>
    have hw := ho.1
    by_cases hs : stop 0 (survey v w).slots (survey v w).bits ≤ v.data.size
    · simp only [attempt,ite_eq_left (And.intro hw hs)]
      exact ⟨iff_of_true trivial hs,fun _ => ⟨rfl,rfl⟩⟩
    · rw [rejected v x (fun he => hs he.2)]
      exact ⟨iff_of_false (fun he => by cases he) hs,fun he => by cases he⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
