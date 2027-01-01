import URMRawProbe

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

structure Walk where
  bits : List Bool
  paid : ℕ
  released : List Bool

/-- The marker and decision timer are distinct. At exhaustion
the force word is the answer, including for the empty mask. -/
def unrankLoop :
    List Bool → Context → List Bool → List Bool → List Bool → List Bool → Walk
  | [], c, s, q, _, _ => ⟨q,c.tapes.paid,clearTape s⟩
  | _::js, c, s, q, d, x =>
    let u := attempt c s q d
    let z := debitIndex x u.reply.count
    let v := commitMasks u.pending z.2
    unrankLoop js u.reply.next u.markerTape v.1 v.2 z.1

theorem unrankLoop_eq (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (j p : ℕ) (s : List Bool) (q d : Bus m) (x : Bus (m+1)) (g l v f : ℕ) :
    unrankLoop (marks j) (context w k r t b p) s (List.ofFn q) (List.ofFn d) (List.ofFn x) =
      let a := Pulse.descendBits (query n m r t b w k) j s q d x g l v f
      Walk.mk (List.ofFn a.result.out.value) (p+j*probeReserve n m r) [] := by
  induction j generalizing p s q d x g l v f with
  | zero => simp [marks,unrankLoop,context,ready,clear_eq,Pulse.descendBits]
  | succ j ih =>
    let u := Pulse.shift m s
    let a := query n m r t b w k q (Pulse.clearAt u.1 d)
    let y := balance x a.out.value
    let z := Pulse.update u.1 y.value.2 q d (Pulse.clearAt u.1 d)
    have h := ih (p+probeReserve n m r) u.2 z.value.1 z.value.2 y.value.1
      (g+a.out.gates+y.gates+z.gates) (l+a.reads) (v+a.writes) (f+Pulse.roundFee m)
    dsimp only [z,y,a,u] at h
    simp only [marks_succ j,unrankLoop,attempt_eq,debitIndex_eq,commitMasks_eq,
      Pulse.descendBits,h,pay_step]

def unrankBits (js : List Bool) (c : Context) (q d x : List Bool) :=
  let h := marker js
  unrankLoop h.1 c h.2 q d x

theorem unrank_eq (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (p : ℕ) (q d : Bus m) (x : Bus (m+1)) :
    unrankBits (marks m) (context w k r t b p) (List.ofFn q) (List.ofFn d) (List.ofFn x) =
      let z := Pulse.downward (query n m r t b w k) q d x
      Walk.mk (List.ofFn z.result.out.value) (p+m*probeReserve n m r) [] := by
  rw [unrankBits,marker_eq]
  exact unrankLoop_eq w k r t b m p (Pulse.tape m 0) q d x 0 0 0 (2*(m+1))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.unrankLoop_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.unrank_eq
