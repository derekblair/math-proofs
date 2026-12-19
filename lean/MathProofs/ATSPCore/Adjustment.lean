import MathProofs.ATSPCore.Switch

/-! A complete dual update plus closure or re-rooting at fixed indices. -/
namespace ATSPCore.Chip
open Finset Circuit
open scoped Classical
variable {X V : Type} [DecidableEq V] {G H : Bank X} {b B k : ℕ} {s : X → State V}
  {w : X → Hungarian.Table V} {R U : X → Finset V}

def updateCost (B : ℕ) := addCost (B+1) 0 (slackCost B) + subCost (B+1) 0 (slackCost B) + 4

@[macro_inline] def dualP (d : Data G b w R U) (r : Ready G B s) (e : V × V) (v : V) :
    WordBits G (updateCost B) (B+1) (fun x =>
      (Hungarian.raiseDual (s x).t (Hungarian.slack (w x) (s x).t e)).d.p v) := by
  intro i hi
  have g := mux (r.left v) (((r.p v).add (slackBits d r e)) i hi) (r.p v i hi)
  refine (Has.mono g (show _ ≤ updateCost B by unfold updateCost; omega)).convert ?_
  intro x
  by_cases h : v ∈ (s x).t.X <;> simp [Hungarian.raiseDual,h]

@[macro_inline] def dualQ (d : Data G b w R U) (r : Ready G B s) (e : V × V) (v : V) :
    WordBits G (updateCost B) (B+1) (fun x =>
      (Hungarian.raiseDual (s x).t (Hungarian.slack (w x) (s x).t e)).d.q v) := by
  intro i hi
  have g := mux (r.right v) ((subtract (r.q v) (slackBits d r e)) i hi) (r.q v i hi)
  refine (Has.mono g (show _ ≤ updateCost B by unfold updateCost; omega)).convert ?_
  intro x
  by_cases h : v ∈ (s x).t.Y <;> simp [Hungarian.raiseDual,h]

@[macro_inline] def patched (r : Ready G B s) (u y v j : V) :
    Has G (updateCost B) (fun x => Hungarian.patch ((s x).t.alt u) u y v = j) :=
  if h : v = u then
    ((Has.lit G (y=j)).convert (by simp [Hungarian.patch,h])).mono (by unfold updateCost; omega)
  else ((r.alt u v j).convert (by simp [Hungarian.patch,h])).mono (by unfold updateCost; omega)

@[macro_inline] def changeState (d : Data G b w R U) (r : Ready G B s) (u y : V) (o : Option V) :
    Writes G (updateCost B) B (fun x => update (w x) (s x) u y o) := by
  have z : 0 ≤ updateCost B := Nat.zero_le _
  have a : 1 ≤ updateCost B := by unfold updateCost; omega
  have c : 2 ≤ updateCost B := by unfold updateCost; omega
  intro i
  cases o with
  | none =>
    rcases i with _|⟨v|v|v|v|⟨v,j⟩|⟨v,i,j⟩|⟨v,i⟩|⟨v,i⟩⟩
    · exact (Has.lit G False).mono a
    · exact (r.row v).mono z
    · exact (inserted v y (r.col v)).mono c
    · exact (r.left v).mono z
    · exact (r.right v).mono z
    · exact patched r u y v j
    · exact (r.alt v i j).mono z
    · exact dualP d r (u,y) v i i.isLt
    · exact dualQ d r (u,y) v i i.isLt
  | some l =>
    rcases i with _|⟨v|v|v|v|⟨v,j⟩|⟨v,i,j⟩|⟨v,i⟩|⟨v,i⟩⟩
    · exact (Has.lit G True).mono a
    · exact (r.row v).mono z
    · exact (r.col v).mono z
    · exact ((inserted v l (r.left v)).mono c).convert fun _ => by
        simp [observe,update,Hungarian.grow,Hungarian.raiseDual]
    · exact ((inserted v y (r.right v)).mono c).convert fun _ => by
        simp [observe,update,Hungarian.grow,Hungarian.raiseDual]
    · exact (r.result v j).mono z
    · simp only [observe,update,Hungarian.grow,Hungarian.raiseDual]
      by_cases h : v = l
      · simp only [h,↓reduceIte]
        exact patched r u y i j
      simp only [h,↓reduceIte]
      exact (r.alt v i j).mono z
    · exact dualP d r (u,y) v i i.isLt
    · exact dualQ d r (u,y) v i i.isLt

end ATSPCore.Chip
