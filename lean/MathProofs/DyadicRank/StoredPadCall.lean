import MathProofs.DyadicRank.StoredPadPrepare

/-! A supplied program may destroy its entire file. After the call,
two instructions copy its answer into the caller's slot zero. -/
noncomputable section
namespace DyadicRank.StoredPad
open StoredJet (Site Program)
open StoredNumber (Reg)
open StoredBind (fill)
open StoredBuild.Block (move run_move outside)
open Tape (Formula Code run run_append)
open Tape.Formula (File slot slot_ne value)
variable {n m p h : ℕ} {R : Type} [CommRing R]

def copyOut {J : Type} (i j : J) : Code J := [(i,.const 1),(i,.mul i j)]

def call (h : ℕ) (P : Program m p) (f : Site m p → Formula (Site n p)) : Program n p :=
  let d := space m p P.k h
  let e : Reg m p P.k → File (Site n p) d := port (Site n p) d
  let tail := copyOut (slot (Site n p) d 0) (e (slot (Site m p) P.k 0))
  ⟨d,fill d (initRow P.k f) (positions (Fintype.card (Reg m p P.k))) (move e P.code ++ tail)⟩

set_option maxHeartbeats 800000 in
theorem call_eq (P : Program m p) (hh : 1 ≤ h) {f : Site m p → Formula (Site n p)}
    (hf : ∀ i, Small h (f i)) (v : Site n p → R) :
    Computes (call h P f) v (StoredSynth.result P (fun i => value v (f i))) := by
  intro x hx
  let D := Fintype.card (Reg m p P.k)
  let d := space m p P.k h
  let e : Reg m p P.k → File (Site n p) d := port (Site n p) d
  let i := slot (Site n p) d 0
  let t := slot (Site m p) P.k 0
  have hd : D ≤ d := by change D ≤ 2*D+h; omega
  have hi : Function.Injective e := port_injective hd
  have hn : e t ≠ i :=
    (slot_ne (Site n p) (Nat.succ_pos _) (Nat.le_trans (StoredNumber.place t).isLt hd)).symm
  obtain ⟨y,ht,hy,he⟩ := prepare P.k hh hf v x hx
  let z := run (move e P.code) y
  have hu (j : Site n p) : z (.inl j) = v j :=
    (outside e P.code y (.inl j) (fun a => by simp [e,port,slot])).trans (hy j)
  have hz : z (e t) = StoredSynth.result P (fun j => value v (f j)) := by
    refine (run_move hi P.code y t).trans ?_
    change y ∘ e = _ at he
    exact congrArg (fun w => run P.code w t) he
  have hout : run (call h P f).code x = run (copyOut i (e t)) z := by
    change run (fill d (initRow P.k f) (positions D) (move e P.code ++ copyOut i (e t))) x = _
    rw [ht,run_append]
  rw [hout]
  constructor
  · intro j
    change run (copyOut i (e t)) z (.inl j) = v j
    have hji : Sum.inl j ≠ i := by simp [i,slot]
    simp only [copyOut,run,Function.update_of_ne hji,hu]
  · change run (copyOut i (e t)) z i = _
    simp only [copyOut,run,Tape.eval,Function.update_self,Function.update_of_ne hn,
      Int.cast_one,one_mul,hz]

end DyadicRank.StoredPad
