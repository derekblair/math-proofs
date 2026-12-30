import MathProofs.DyadicRank.StoredPadAdd

/-! Negation uses a fresh literal after the program returns. Only
the output slot must remain live at this point. -/
namespace DyadicRank.StoredPad
open StoredJet (Program Site)
open StoredBuild.Block (move move_simple shift)
open StoredBind (simple_cons)
open Tape (run run_append)
open Tape.Formula (slot slot_ne)
open Tape.Ram (SimpleCode)
variable {n p L : ℕ} {P : Program n p} {R : Type} [CommRing R]
variable {v : Site n p → R} {y : R}

def minus (P : Program n p) : Program n p :=
  let k := P.k+1
  let i := slot (Site n p) k 0
  let j := slot (Site n p) k 1
  ⟨k,move (shift k 0) P.code ++ [(j,.const (-1)),(i,.mul i j)]⟩

theorem minus_eq (hP : Computes P v y) : Computes (minus P) v (-y) := by
  dsimp only [Computes,minus]
  intro x hx
  let k := P.k+1
  let i := slot (Site n p) k 0
  let j := slot (Site n p) k 1
  let a := run (move (shift k 0) P.code) x
  let b := Function.update a j (-1)
  obtain ⟨ha,_,hy⟩ := hP.relocate (show 0+P.k ≤ k by unfold k; omega) x hx
  have he : run (move (shift k 0) P.code ++ [(j,.const (-1)),(i,.mul i j)]) x =
      Function.update b i (b i * b j) := by
    simp only [run_append,run,Tape.eval,Int.cast_neg,Int.cast_one,b,a]
  have hij : i ≠ j := slot_ne (Site n p) (by decide : 0 < 1) (by unfold k; omega : 1 ≤ k)
  rw [he]
  constructor
  · intro l
    rw [Function.update_of_ne (show Sum.inl l ≠ i by simp [i,slot])]
    unfold b
    rw [Function.update_of_ne (show Sum.inl l ≠ j by simp [j,slot])]
    exact ha l
  · change Function.update b i (b i * b j) i = _
    rw [Function.update_self]
    unfold b
    rw [Function.update_of_ne hij,Function.update_self,mul_neg_one]
    exact congrArg Neg.neg hy

theorem minus_fits (hP : Fits P L) : Fits (minus P) (L+2) := by
  obtain ⟨hp,hl,hu⟩ := hP
  let k := P.k+1
  let i := slot (Site n p) k 0
  let j := slot (Site n p) k 1
  refine ⟨(move_simple (shift k 0) hp).append (simple_cons j (.const (-1))
    (Or.inr (Or.inr rfl)) (SimpleCode.single i (.mul i j) True.intro)),?_,?_⟩
  · simp only [minus,List.length_append,move,List.length_map,List.length_cons,List.length_nil]
    exact Nat.add_le_add_right hl 2
  · change P.k+1+1 ≤ L+2
    omega

end DyadicRank.StoredPad
