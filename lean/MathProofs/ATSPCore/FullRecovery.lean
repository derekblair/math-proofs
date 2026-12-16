import MathProofs.ATSPCore.RecoverySpace

/-! Combined correctness and charges for the finite family with both
parameter words supplied as data. The space bound reserves the entire family. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I

def findCore (s : Shelf V I b) (a : Instance V I b) (depth budget : List Bool) :=
  encoded (fun i => (s.2 i).1.val) (fields a) depth budget

def compute (s : Shelf V I b) (a : Instance V I b) (depth budget : List Bool) :=
  recoverRun (kitFor s (number depth)) s.1.val a (findCore s a depth budget)

/-- The matrix, factors and both parameter words come after the
dimension-dependent code, which is reused for every instance. -/
theorem full_recovery :
    ∃ e : ℕ, ∀ (V I : Type) [Fintype V] [Fintype I] (b : ℕ),
    let n := Fintype.card V
    let w := Fintype.card I
    ∃ s : Shelf V I b, ∀ (a : Instance V I b) (depth budget : List Bool),
      let L := number depth
      let m := number budget
      let t := cap V L
      let d := min m n
      let g := obstructionGates n w b t
      let x := (findCore s a depth budget).value
      let z := optimizeAfter a L x
      let u := resumeBill a L x
      let r := compute s a depth budget
      let p := max (6*n+6+live n g d) (n+1+(1+u.2))
      SearchAnswer a L m x ∧
      (if ∃ S, Fits (a.N.Admits a.w L) univ m S then Answer a.w z else z = none) ∧
      Models r z (decodeTime n depth.length budget.length + time n g t d + (1+u.1)) p ∧
      ∀ N : ℕ, n ≤ N → w ≤ N → b ≤ N → r.peak + familySize n w b ≤ (N+2)^e := by
  obtain ⟨e,poly⟩ := peak_poly
  refine ⟨e,?_⟩
  intro V I fv fi b
  obtain ⟨d,ld,hd⟩ := detector V I b
  obtain ⟨c,hc,ok⟩ := encoded_search V I b
  let s : Shelf V I b := (⟨d,ld⟩,fun i => (⟨c i,hc i⟩,Classical.choice (toolkit V I b i.val)))
  refine ⟨s,fun a depth budget => ?_⟩
  obtain ⟨ans,t,p⟩ := ok a depth budget
  obtain ⟨valid,cost⟩ := recover_ok (kitFor s (number depth)) hd a ans t p
  refine ⟨ans,valid,cost,?_⟩
  intro N hn ha hb
  exact (Nat.add_le_add_right cost.liveBits _).trans
    (poly V I b a (number depth) (number budget) (findCore s a depth budget).value N hn ha hb)

end ATSPCore.Meter
