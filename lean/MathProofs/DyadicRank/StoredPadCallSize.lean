import MathProofs.DyadicRank.StoredPadCall

/-! Count each initialization instruction, every relocated gate and
the return copy. The same bound covers the complete scratch file. -/
noncomputable section
namespace DyadicRank.StoredPad
open StoredJet (Site Program)
open StoredNumber (Reg)
open StoredBind (fill_spec simple_cons)
open StoredBuild.Block (move move_simple)
open Tape (Formula)
open Tape.Formula (File slot)
open Tape.Ram (SimpleCode)
variable {n m p h L : ℕ}

def charge (m p h L : ℕ) := ((2+p)*m+L)*(h+2)+h+L+2

theorem call_fits {P : Program m p} (hp : Fits P L) (hh : 1 ≤ h)
    {f : Site m p → Formula (Site n p)} (hf : ∀ i, Small h (f i)) :
    Fits (call h P f) (charge m p h L) := by
  let D := Fintype.card (Reg m p P.k)
  let d := space m p P.k h
  let e : Reg m p P.k → File (Site n p) d := port (Site n p) d
  let i := slot (Site n p) d 0
  let t := e (slot (Site m p) P.k 0)
  have hD : D ≤ (2+p)*m+L := by
    unfold D
    rw [StoredNumber.card]
    exact Nat.add_le_add_left hp.2.2 _
  have hcost (xs : List (StoredBind.Aux D)) :
      (xs.map fun a => (initRow P.k f a).size).sum ≤ xs.length*h := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ h]
      exact Nat.add_le_add (init_small P.k hh hf a).2 ih
  have hs : SimpleCode (copyOut i t) :=
    simple_cons i (.const 1) (Or.inr (Or.inl rfl)) (SimpleCode.single i (.mul i t) True.intro)
  obtain ⟨ha,he⟩ := fill_spec (k := d) (initRow P.k f) (fun a => (init_small P.k hh hf a).1)
    (positions D) _ ((move_simple e hp.1).append hs)
  have hc := hcost (positions D)
  rw [positions,List.length_map,List.length_finRange] at hc
  have hu := Nat.mul_le_mul_right h hD
  unfold charge
  rw [Nat.mul_add ((2+p)*m+L) h 2]
  refine ⟨ha,he.trans_le ?_,?_⟩
  · have hl := hp.2.1
    rw [List.length_append,move,List.length_map,show (copyOut i t).length = 2 from rfl]
    have hw : ((positions D).map fun a => (initRow P.k f a).size).sum ≤ D*h := hc
    omega
  · change 2*D+h+1 ≤ _
    omega

end DyadicRank.StoredPad
