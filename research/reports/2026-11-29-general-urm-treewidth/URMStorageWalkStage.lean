import URMStorageWalkProbe
import URMSpindleSplitBoot

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

/-- Supply disjoint copies to the probe and commitment. -/
def walkMasks (a q d : List Bool) : Pending :=
  let i := walkCopy a
  let j := walkCopy q
  let k := walkCopy d
  let h := walkCopy j.kept
  let u := zipPass (fun bit v => v || bit) 1 i.kept j.made
  let v := zipPass (fun bit w => w && !bit) 2 i.made k.made
  let w := walkCopy v.bits
  ⟨h.made,w.made,u.bits,w.kept,h.kept,k.kept⟩

theorem walkMasks_eq (a q d : List Bool) : walkMasks a q d = stageMasks a q d := by
  simp only [walkMasks,walkCopy_eq,stageMasks]

def walkAttempt (c : Context) (s q d : List Bool) : Progress × ℕ :=
  let a := shiftMarker s c.tapes
  let h := walkMasks a.1 q d
  let v := walkProbe {c with tapes := a.2.2} h.required h.allowed
  (⟨h,v.1,a.2.1⟩,v.2)

theorem walkAttempt_spec (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (p : ℕ) (s : List Bool) (q d : Bus m) :
    let c := context w k r t b p
    let z := walkAttempt c s (List.ofFn q) (List.ofFn d)
    z.1 = attempt c s (List.ofFn q) (List.ofFn d) ∧ z.2 ≤ probeReserve n m r := by
  have same : ({(context w k r t b p) with tapes := ready n m r t b p} : Context) =
      context w k r t b p := rfl
  have tapes : (context w k r t b p).tapes = ready n m r t b p := rfl
  have h := walkProbe_spec w k r t b p q (Pulse.clearAt (Pulse.shift m s).1 d)
  simp only [walkAttempt,walkMasks_eq,attempt,tapes,shiftMarker_eq,same,required_eq,allowed_eq]
  refine ⟨?_,h.2⟩
  rw [h.1]

/-- Recover the instruction count once. The initial cell and
the objective tape use the same execution as the opening bill. -/
def walkBoot (u : Sizes) (t b k : List Bool) (p : ℕ) : Boot × ℕ :=
  let x := Extent.recover u.exponent u.recoverEdges t
  let v := Storage.play ⟨u.cell,u.edges,u.socket,x.steps⟩ x.code b
  let y := v.1
  let z := Spindle.targetHeads ⟨y.next.socket,[]⟩ ⟨y.bits,[]⟩
  let s : Supply := ⟨renewSocket y.next z.timer.live,u.bank,y.code,y.bank,p+allowance y⟩
  (⟨z.answer.live,⟨z.key.live,k,s⟩⟩,p+v.2)

theorem walkBoot_spec {r : ℕ} (t b : List Bool) (k : Bus (m+1)) (p : ℕ)
    (len : t.length = tapeBits n m r) :
    let z := walkBoot (sizes n m) t b (List.ofFn k) p
    z.1 = boot (sizes n m) t b (List.ofFn k) p ∧ z.2 ≤ p+reserve n m r := by
  have u : Kit.mk (marks (cellBits n m)) (marks m) (marks (2+(n+1))) (marks r) =
      kit n m r := rfl
  obtain ⟨out,cost⟩ := Storage.play_spec n m r t b
  dsimp only
  rw [← Spindle.bootHeads_eq]
  simp only [walkBoot,Spindle.bootHeads,sizes,Extent.recover_eq t len,u]
  refine ⟨?_,Nat.add_le_add_left cost p⟩
  rw [out]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.walkMasks_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.walkAttempt_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.walkBoot_spec
