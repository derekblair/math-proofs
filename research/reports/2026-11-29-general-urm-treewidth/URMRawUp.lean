import URMRawDown

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

def rankLoop :
    List Bool → Context → List Bool → List Bool → List Bool → List Bool → List Bool → Walk
  | [], c, s, _, _, _, acc => ⟨acc,c.tapes.paid,clearTape s⟩
  | _::js, c, s, xs, q, d, acc =>
    let u := attempt c s q d
    let bit := xs.headD false
    let v := commitMasks u.pending bit
    let z := creditIndex bit u.reply.count acc
    rankLoop js u.reply.next u.markerTape xs.tail v.1 v.2 z

theorem rankLoop_eq (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (j p : ℕ) (s xs : List Bool) (q d : Bus m) (acc : Measured (Bus (m+1))) (f : ℕ) :
    rankLoop (marks j) (context w k r t b p) s xs
        (List.ofFn q) (List.ofFn d) (List.ofFn acc.out.value) =
      let a := Pulse.ascendBits (query n m r t b w k) j s xs q d acc f
      Walk.mk (List.ofFn a.result.out.value) (p+j*probeReserve n m r) [] := by
  induction j generalizing p s xs q d acc f with
  | zero => simp [marks,rankLoop,context,ready,clear_eq,Pulse.ascendBits]
  | succ j ih =>
    let u := Pulse.shift m s
    let a := query n m r t b w k q (Pulse.clearAt u.1 d)
    let bit := xs.headD false
    let v := Pulse.update u.1 bit q d (Pulse.clearAt u.1 d)
    let z := offset bit a.out.value acc.out.value
    have h := ih (p+probeReserve n m r) u.2 xs.tail v.value.1 v.value.2
      ⟨⟨z.value,acc.out.gates+a.out.gates+v.gates+z.gates⟩,
        acc.reads+a.reads,acc.writes+a.writes⟩ (f+(Pulse.roundFee m+2))
    dsimp only [z,v,bit,a,u] at h
    simp only [marks_succ j,rankLoop,attempt_eq,creditIndex_eq,commitMasks_eq,
      Pulse.ascendBits,h,pay_step]

def rankBits (js : List Bool) (c : Context) (q d xs : List Bool) :=
  let v := duplicate js
  let h := marker v.kept
  rankLoop h.1 c h.2 xs q d (fill (true::v.made) [])

theorem rank_eq (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (p : ℕ) (q d x : Bus m) :
    rankBits (marks m) (context w k r t b p) (List.ofFn q) (List.ofFn d) (List.ofFn x) =
      let z := Pulse.upward (query n m r t b w k) q d x
      Walk.mk (List.ofFn z.result.out.value) (p+m*probeReserve n m r) [] := by
  have h := rankLoop_eq w k r t b m p (Pulse.tape m 0) (List.ofFn x) q d
    ⟨⟨zero (m+1),0⟩,0,0⟩ (2*(m+1)+2*m)
  simp only [rankBits,duplicate_eq,marker_eq,← marks_succ m,fill_eq,Pulse.upward,
    emit_spec,List.append_nil,List.length_ofFn,Pulse.retire]
  simpa only [zero_bits] using h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.rankLoop_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.rank_eq
