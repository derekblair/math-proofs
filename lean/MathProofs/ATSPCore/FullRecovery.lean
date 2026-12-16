import MathProofs.ATSPCore.RecoverySpace
import MathProofs.ATSPCore.Continuation

/-! Combined correctness and charges for the finite family with both
parameter words supplied as data. The space bound reserves the entire family. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

/-- The matrix, factors and both parameter words come after the
dimension-dependent code, which is reused for every instance. -/
theorem full_recovery :
    ∃ e : ℕ, ∀ (V I : Type) [Fintype V] [Fintype I] (b : ℕ),
    let n := Fintype.card V
    let w := Fintype.card I
    ∃ s : Shelf V I b, s.Generated (Emit.Order.all V) (Emit.Order.all I) ∧
    ∀ (a : Instance V I b) (depth budget : List Bool),
      let L := number depth
      let m := number budget
      let t := cap V L
      let d := min m n
      let g := obstructionGates n w b t
      let x := (findCore s (fields a) depth budget).value
      let z := optimizeAfter a L x
      let u := resumeBill a L x
      let r := compute s (fields a) depth budget
      let p := n+1 + max (6*n+6+live n g d) (n+1+(1+u.2))
      SearchAnswer a L m x ∧
      (if ∃ S, Fits (a.N.Admits a.w L) univ m S then Answer a.w z else z = none) ∧
      Models r z (decodeTime n depth.length budget.length + time n g t d + (1+u.1)) p ∧
      ∀ N : ℕ, n ≤ N → w ≤ N → b ≤ N → r.peak + resident n w b ≤ (N+2)^e := by
  obtain ⟨e,poly⟩ := peak_poly
  refine ⟨e,?_⟩
  intro V I fv fi b
  let ov := Emit.Order.all V
  let oi := Emit.Order.all I
  obtain ⟨ld,hd⟩ := generated_detector ov oi b
  obtain ⟨hc,ok⟩ := encoded_generated ov oi b
  obtain ⟨net,h,e⟩ := Chip.matching_resources V I b
  let c := generatedBank ov oi b
  let s : Shelf V I b := (⟨Emit.lowNet ov oi b,ld⟩,fun i => (⟨c i,hc i⟩,withMatcher ov oi i.val net e h))
  refine ⟨s,⟨rfl,fun i => ⟨rfl,rfl,rfl⟩⟩,fun a depth budget => ?_⟩
  obtain ⟨ans,t,p⟩ := ok a depth budget
  obtain ⟨valid,cost⟩ := recover_ok (kitFor s (number depth)) hd a ans t p
  obtain ⟨v,cnt,u⟩ := continuation s (fields a) depth budget
  have peak := u.trans (Nat.add_le_add_left cost.liveBits _)
  refine ⟨ans,valid,⟨v.trans cost.value,cost.safe,cnt.trans_le cost.work,peak⟩,?_⟩
  intro N hn ha hb
  exact (Nat.add_le_add_right peak _).trans
    (poly V I b a (number depth) (number budget) (findCore s (fields a) depth budget).value N hn ha hb)

end ATSPCore.Meter
