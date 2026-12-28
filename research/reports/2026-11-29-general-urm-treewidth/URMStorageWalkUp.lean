import URMStorageWalkDown

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

def walkUp :
    List Bool → Context → List Bool → List Bool → List Bool → List Bool → List Bool →
      Bill → Walk × Bill
  | [], c, s, _, _, _, acc, e => (⟨acc,c.tapes.paid,walkDrain s⟩,e)
  | _::js, c, s, xs, q, d, acc, e =>
    let u := walkAttempt c s q d
    let bit := xs.headD false
    let v := commitMasks u.1.pending bit
    let z := creditIndex bit u.1.reply.count acc
    walkUp js u.1.reply.next u.1.markerTape xs.tail v.1 v.2 z (e.add u.2)

theorem walkUp_spec (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (j p : ℕ) (s xs : List Bool) (q d : Bus m) (acc : Bus (m+1)) (e : Bill) (ok : covered e p) :
    let c := context w k r t b p
    let z := walkUp (marks j) c s xs (List.ofFn q) (List.ofFn d) (List.ofFn acc) e
    z.1 = rankLoop (marks j) c s xs (List.ofFn q) (List.ofFn d) (List.ofFn acc) ∧
      covered z.2 z.1.paid := by
  induction j generalizing p s xs q d acc e with
  | zero =>
    refine ⟨?_,ok⟩
    simp only [show marks 0 = [] from rfl,walkUp,rankLoop,walkDrain_eq]
  | succ j ih =>
    let u := Pulse.shift m s
    let a := query n m r t b w k q (Pulse.clearAt u.1 d)
    let bit := xs.headD false
    let v := Pulse.update u.1 bit q d (Pulse.clearAt u.1 d)
    let z := offset bit a.out.value acc
    have step := walkAttempt_spec w k r t b p s q d
    have h := ih (p+probeReserve n m r) u.2 xs.tail v.value.1 v.value.2 z.value _
      (cover_add ok step.2)
    simp only [marks_succ j,walkUp,rankLoop,step.1,attempt_eq,creditIndex_eq,commitMasks_eq]
    exact h

def walkRank (js : List Bool) (c : Context) (q d xs : List Bool) (e : Bill) :=
  let v := walkCopy js
  let h := marker v.kept
  walkUp h.1 c h.2 xs q d (fill (true::v.made) []) e

theorem walkRank_spec (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (p : ℕ) (q d x : Bus m) (e : Bill) (ok : covered e p) :
    let c := context w k r t b p
    let z := walkRank (marks m) c (List.ofFn q) (List.ofFn d) (List.ofFn x) e
    z.1 = rankBits (marks m) c (List.ofFn q) (List.ofFn d) (List.ofFn x) ∧
      covered z.2 z.1.paid := by
  simp only [walkRank,rankBits,walkCopy_eq,duplicate_eq,marker_eq,← marks_succ m,fill_eq,
    ← zero_bits]
  exact walkUp_spec w k r t b m p (Pulse.tape m 0) (List.ofFn x) q d (zero (m+1)) e ok

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.walkUp_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.walkRank_spec
