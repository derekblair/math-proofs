import MathProofs.DyadicRank.StoredBuildJoin

/-! The final addition takes both answers from the same run.
Only scratch and input separation are used. -/
namespace DyadicRank.StoredBuild
open Tape (run run_append)
open Tape.Formula (File slot initial)
open Block (move shift shift_injective emitTo emit_run run_move outside)
open StoredJet (Site Program)
open StoredSynth (result)
variable {n p : ℕ} {R : Type} [CommRing R]

theorem join_eq (P : Program n p) (a : Block (Site n p)) (v : Site n p → R) :
    result (joinTape P a) v = result P v + Block.eval v a := by
  let k := P.k+a.cost
  let i := slot (Site n p) k 0
  let j := slot (Site n p) k (P.k+1)
  let f : File (Site n p) P.k → File (Site n p) k := shift k 0
  have hp := a.positive
  have hu : P.k+1 ≤ k := by unfold k; omega
  have hf : Function.Injective f := shift_injective (by omega)
  have hh : P.k+1+a.cost ≤ k+1 := by unfold k; omega
  obtain ⟨y,hy,hi,hz,ha⟩ := emit_run v a (P.k+1) hh (initial k v) (fun _ => rfl)
  obtain ⟨he,hj⟩ := restart hu v y hi hz
  have hx : run (move f P.code) y i = result P v := by
    have h := run_move hf P.code y (slot (Site n p) P.k 0)
    change y ∘ f = _ at he
    rw [he] at h
    have h₀ : f (slot (Site n p) P.k 0) = i := Block.shift_first (Site n p) P.k k 0
    rw [h₀] at h
    exact h
  have hw : run (move f P.code) y j = Block.eval v a :=
    (outside f P.code y j hj).trans ha
  change run (emitTo k a (P.k+1) (move f P.code ++ [(i,.add i j)])) (initial k v) i = _
  rw [hy,run_append]
  simp only [run,Tape.eval,Function.update_self,hx,hw]

end DyadicRank.StoredBuild
