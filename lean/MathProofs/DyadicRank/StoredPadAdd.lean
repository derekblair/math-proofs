import MathProofs.DyadicRank.StoredPadKernel

/-! Keep the first output in slot zero. The second program can reuse
everything above it, even if the first one left nonzero scratch. -/
namespace DyadicRank.StoredPad
open StoredJet (Program Site)
open StoredBuild.Block (move move_simple shift)
open Tape (run run_append)
open Tape.Formula (slot)
open Tape.Ram (SimpleCode)
variable {n p L M : ℕ} {P Q : Program n p} {R : Type} [CommRing R]
variable {v : Site n p → R} {y z : R}

def plus (P Q : Program n p) : Program n p :=
  let k := P.k+Q.k+1
  let i := slot (Site n p) k 0
  let j := slot (Site n p) k 1
  ⟨k,(move (shift k 0) P.code ++ move (shift k 1) Q.code) ++ [(i,.add i j)]⟩

theorem plus_eq (hP : Computes P v y) (hQ : Computes Q v z) :
    Computes (plus P Q) v (y+z) := by
  dsimp only [Computes,plus]
  intro x hx
  let k := P.k+Q.k+1
  let i := slot (Site n p) k 0
  let j := slot (Site n p) k 1
  let a := run (move (shift k 0) P.code) x
  let b := run (move (shift k 1) Q.code) a
  obtain ⟨ha,_,hy⟩ := hP.relocate (show 0+P.k ≤ k by unfold k; omega) x hx
  obtain ⟨hb,hl,hz⟩ := hQ.relocate (show 1+Q.k ≤ k by unfold k; omega) a ha
  have he : run (move (shift k 0) P.code ++ move (shift k 1) Q.code ++ [(i,.add i j)]) x =
      Function.update b i (b i + b j) := by
    simp only [run_append,run,Tape.eval,b,a]
  rw [he]
  constructor
  · intro l
    rw [Function.update_of_ne (show Sum.inl l ≠ i by simp [i,slot])]
    exact hb l
  · change Function.update b i (b i + b j) i = _
    rw [Function.update_self]
    exact congrArg₂ (· + ·) ((hl 0 (by decide)).trans hy) hz

theorem plus_fits (hP : Fits P L) (hQ : Fits Q M) : Fits (plus P Q) (L+M+1) := by
  obtain ⟨hp,hl,hu⟩ := hP
  obtain ⟨hq,hm,hv⟩ := hQ
  let k := P.k+Q.k+1
  let i := slot (Site n p) k 0
  let j := slot (Site n p) k 1
  refine ⟨((move_simple (shift k 0) hp).append (move_simple (shift k 1) hq)).append
    (SimpleCode.single i (.add i j) True.intro),?_,?_⟩
  · simp only [plus,List.length_append,move,List.length_map,List.length_singleton]
    exact Nat.succ_le_succ (Nat.add_le_add hl hm)
  · change P.k+Q.k+1+1 ≤ L+M+1
    omega

end DyadicRank.StoredPad
