import MathProofs.DyadicRank.FlatGaugeCounter

/-! Two heads on one blank tape. The counter starts at the origin.
The frontier head has just passed one cell to extend the payload.
Only a carry reaching a blank digit consults the remaining space.
It needs one more frontier cell to grow the digit prefix. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey

/-- A successful increment reports whether the frontier took the
extra step. The three units for that step include the move home.
Delay carried writes so failure does not change a digit. -/
def tick (s : List Unit) : List Bool → Option (List Bool × Bool) × ℕ
  | [] =>
    match s with
    | [] => (none,2)
    | _ :: _ => (some ([false],true),5)
  | true :: xs => (some (false :: xs,false),2)
  | false :: xs =>
    let t := tick s xs
    match t.1 with
    | none => (none,t.2+3)
    | some (ys,b) => (some (true :: ys,b),t.2+4)

theorem tick_eq (xs : List Bool) :
    ((ripple xs).1.length = xs.length ∧
      ∀ s, tick s xs = (some ((ripple xs).1,false),(ripple xs).2)) ∨
    ((ripple xs).1.length = xs.length+1 ∧ zeros xs = xs.length ∧
      tick [] xs = (none,3*xs.length+2) ∧
      ∀ u s, tick (u :: s) xs = (some ((ripple xs).1,true),3+(ripple xs).2)) := by
  induction xs with
  | nil => exact Or.inr ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  | cons b xs ih =>
    cases b
    · rcases ih with ⟨hl,ht⟩ | ⟨hl,hz,hf,ht⟩
      · refine Or.inl ⟨?_,fun s => ?_⟩
        · exact congrArg Nat.succ hl
        · simp only [tick,ht s,ripple]
      · refine Or.inr ⟨congrArg Nat.succ hl,congrArg Nat.succ hz,?_,fun u s => ?_⟩
        · simp only [tick,hf,List.length_cons]
          exact Prod.ext rfl (by dsimp only; omega)
        · simp only [tick,ht u s,ripple]
          exact Prod.ext rfl (by dsimp only; omega)
    · exact Or.inl ⟨rfl,fun _ => rfl⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey
