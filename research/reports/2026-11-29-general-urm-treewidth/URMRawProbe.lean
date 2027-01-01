import URMRawBank

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

theorem probeBits_eq (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (p : ℕ) (q d : Bus m) :
    probeBits (context w k r t b p) (List.ofFn q) (List.ofFn d) =
      ⟨List.ofFn (query n m r t b w k q d).out.value,
        context w k r t b (p+probeReserve n m r),[]⟩ := by
  let z := frames (socketLayout n) (condition (fetch (bankLayout n m) b).value q d).value
  have charge := allowance_eq n m r t z
  dsimp only [z] at charge
  simp only [probeBits,context,ready,socket_eq,patchBits_eq,patch_eq,renew_eq]
  rw [charge]
  simp only [playBits_eq,duplicate_eq,socket_eq,renew_eq,output_eq,parts_eq,filterCore_eq,
    clear_eq,probeReserve,query,emit_spec,List.append_nil]

/-- The trial and the commitment consume disjoint words. Prove
each trial projection separately so commitment still sees the
original staged record. -/
theorem required_eq (a q d : Bus m) :
    (stageMasks (List.ofFn a) (List.ofFn q) (List.ofFn d)).required = List.ofFn q := by
  rw [stageMasks_eq]

theorem allowed_eq (a q d : Bus m) :
    (stageMasks (List.ofFn a) (List.ofFn q) (List.ofFn d)).allowed =
      List.ofFn (Pulse.clearAt a d) := by
  rw [stageMasks_eq]

structure Progress where
  pending : Pending
  reply : ReplyBits
  markerTape : List Bool

def attempt (c : Context) (s q d : List Bool) : Progress :=
  let a := shiftMarker s c.tapes
  let h := stageMasks a.1 q d
  let v := probeBits {c with tapes := a.2.2} h.required h.allowed
  ⟨h,v,a.2.1⟩

theorem attempt_eq (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (p : ℕ) (s : List Bool) (q d : Bus m) :
    attempt (context w k r t b p) s (List.ofFn q) (List.ofFn d) =
      let u := Pulse.shift m s
      let z := query n m r t b w k q (Pulse.clearAt u.1 d)
      Progress.mk (stageMasks (List.ofFn u.1) (List.ofFn q) (List.ofFn d))
        ⟨List.ofFn z.out.value,context w k r t b (p+probeReserve n m r),[]⟩ u.2 := by
  have same : ({(context w k r t b p) with tapes := ready n m r t b p} : Context) =
      context w k r t b p := rfl
  have tapes : (context w k r t b p).tapes = ready n m r t b p := rfl
  simp only [attempt,tapes,shiftMarker_eq,same,required_eq,allowed_eq,probeBits_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.probeBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.required_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.allowed_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.attempt_eq
