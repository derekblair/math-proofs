import URMPostorderWalk

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending

open URMTreewidth
variable {p t k d : ℕ}

/-- A depth allowance for each job counts all siblings still waiting below it. -/
def Fits (k : ℕ) : Jobs p t → Prop
  | [] => True
  | (td,_)::js => height td + 1 + js.length ≤ k ∧ Fits k js

theorem Fits.length {js : Jobs p t} (h : Fits k js) : js.length ≤ k := by
  rcases js with _|⟨⟨td,r⟩,tail⟩
  · exact Nat.zero_le _
  · rw [Fits] at h
    rw [List.length_cons]
    omega

theorem Fits.next {u : State p t} (h : Fits k u.1) : Fits k (step u).1 := by
  rcases u with ⟨_|⟨⟨td,r⟩,js⟩,xs⟩
  · exact h
  cases td with
  | leaf => exact h.2
  | introV | forgetV | introE => exact h
  | join a b =>
    simp only [Fits,height] at h
    rw [step]
    split <;> simp only [Fits,List.length_cons] <;> refine ⟨?_,?_,h.2⟩ <;>
      split at h <;> omega

def remaining : Jobs p t → ℕ
  | [] => 0
  | (td,_)::js => td.nodeCount + remaining js

theorem conserved (u : State p t) :
    remaining (step u).1 + (step u).2.length = remaining u.1 + u.2.length := by
  rcases u with ⟨_|⟨⟨td,r⟩,js⟩,xs⟩
  · rfl
  cases td <;> simp only [step]
  all_goals try split
  all_goals simp only [remaining,NiceTD.nodeCount,List.length_cons] <;> omega

theorem prefix_state (td : NiceTD (BitVec p)) (t n : ℕ) :
    let u := pump n (beginWith td t)
    Fits (height td + 1) u.1 ∧ remaining u.1 + u.2.length = td.nodeCount := by
  induction n with
  | zero =>
    simp only [pump,beginWith,Fits,List.length_nil,remaining,add_zero,le_refl,and_self]
  | succ n ih =>
    rw [pump_add n 1]
    exact ⟨Fits.next (u := pump n (beginWith td t)) ih.1,
      (conserved (pump n (beginWith td t))).trans ih.2⟩

/-- A separate stack tape uses preorder self-delimiting trees and fixed slot files.
There is no pointer into the input and no rank field. -/
def push : Jobs p t → List Bool → List Bool
  | [],tail => tail
  | (td,r)::js,tail => treeBits td ++ (codec p t).write r ++ push js tail

abbrev File (p t : ℕ) := List Bool × Tape p t

def file (u : State p t) : File p t := (push u.1 [],u.2)

/-- Only the leading job is parsed. The suffix beneath it stays in place. -/
def tick (d : ℕ) (u : File p t) : Option (File p t) := do
  if u.1.isEmpty then return u
  let (td,bits) ← readTree p d u.1
  let (r,tail) ← (codec p t).read bits
  let v := step ([(td,r)],u.2)
  return (push v.1 tail,v.2)

theorem tick_file {u : State p t} (h : remaining u.1 ≤ d) :
    tick d (file u) = some (file (step u)) := by
  rcases u with ⟨_|⟨⟨td,r⟩,js⟩,xs⟩
  · rfl
  have small : td.nodeCount ≤ d := (Nat.le_add_right _ (remaining js)).trans h
  have ne : ∀ rest, (treeBits td ++ rest).isEmpty = false := by intro rest; cases td <;> rfl
  simp only [tick,file,push,List.append_assoc,ne,
    Bool.false_eq_true,ite_false,readTree_bits td small,Option.bind_eq_bind,
    Option.bind_some,Codec.roundtrip]
  cases td <;> simp only [step]
  all_goals try split
  all_goals rfl

def run (d : ℕ) : ℕ → File p t → Option (File p t)
  | 0,u => some u
  | n+1,u => (tick d u).bind (run d n)

theorem run_file (n : ℕ) {u : State p t} (h : remaining u.1 + u.2.length ≤ d) :
    run d n (file u) = some (file (pump n u)) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [run,tick_file (u := u) ((Nat.le_add_right _ _).trans h),Option.bind_some,pump]
    exact ih ((conserved u).le.trans h)

theorem run_start {td : NiceTD (BitVec p)} {G : SimpleGraph (BitVec p)}
    (h : td.RootValid G t) :
    run td.nodeCount td.nodeCount (file (beginWith td t)) = some ([],sockets t td) := by
  rw [run_file _ (u := beginWith td t) (d := td.nodeCount) (by simp [beginWith,remaining]),finish h]
  rfl

/-- At transition boundaries count the serialized jobs, one spare table and
the growing tape. This omits workspace internal to a transition. -/
def snapshot (u : File p t) (spare : Slots p t) :=
  u.1 ++ (codec p t).write spare ++ u.2.flatMap (socketLayout p t).write

def space (p t d : ℕ) :=
  (Nat.log 2 d + 2)*((t+1)*(1+p)) + d*socketBits p t

theorem push_le (js : Jobs p t) :
    (push js []).length ≤ js.length*((t+1)*(1+p)) + remaining js * socketBits p t := by
  have width : 3+2*p ≤ socketBits p t := by unfold socketBits kinds; omega
  induction js with
  | nil => simp [push,remaining]
  | cons j js ih =>
    obtain ⟨td,r⟩ := j
    have tree := (treeBits_le td).trans (Nat.mul_le_mul_left _ width)
    rw [push,List.length_append,List.length_append,Codec.fixed,List.length_cons,
      Nat.succ_mul js.length,remaining,add_mul td.nodeCount]
    omega

theorem snapshot_le (td : NiceTD (BitVec p)) (n : ℕ) (spare : Slots p t) :
    let u := pump n (beginWith td t)
    (snapshot (file u) spare).length ≤ space p t td.nodeCount := by
  intro u
  have inv := prefix_state td t n
  have len : u.1.length ≤ Nat.log 2 td.nodeCount + 1 :=
    inv.1.length.trans (Nat.add_le_add_right (height_log td) _)
  have cells := (push_le u.1).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ len) _)
  have size : (u.2.flatMap (socketLayout p t).write).length = u.2.length * socketBits p t := by
    have eq := payload_size spare spare u.2
    rw [payload,List.length_append,List.length_append,Codec.fixed,room,two_mul] at eq
    omega
  have sum : remaining u.1 + u.2.length = td.nodeCount := inv.2
  have counts := congrArg (· * socketBits p t) sum
  rw [add_mul] at counts
  simp only [snapshot,file,List.length_append,Codec.fixed,size,space]
  rw [Nat.succ_mul (Nat.log 2 td.nodeCount + 1)]
  omega

theorem prefix_space (td : NiceTD (BitVec p)) (t n : ℕ) :
    ∃ u : File p t, run td.nodeCount n (file (beginWith td t)) = some u ∧
      ∀ spare, (snapshot u spare).length ≤ space p t td.nodeCount := by
  exact ⟨_,run_file n (u := beginWith td t) (d := td.nodeCount) (by simp [beginWith,remaining]),snapshot_le td n⟩

/-- A conservative transfer schedule rewrites even the untouched suffix.
The two lengths are the actual serialized boundary states before and
after a visit. This counts transfers, not computation inside the visit. -/
def boundary (td : NiceTD (BitVec p)) (t n : ℕ) :=
  (snapshot (file (pump n (beginWith td t))) (blank p t)).length

def transfers (td : NiceTD (BitVec p)) (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => transfers td t n + boundary td t n + boundary td t (n+1)

theorem transfers_le (td : NiceTD (BitVec p)) (t n : ℕ) :
    transfers td t n ≤ n * (2 * space p t td.nodeCount) := by
  induction n with
  | zero => simp [transfers]
  | succ n ih =>
    have a : boundary td t n ≤ space p t td.nodeCount := snapshot_le td n (blank p t)
    have b : boundary td t (n+1) ≤ space p t td.nodeCount := snapshot_le td (n+1) (blank p t)
    rw [transfers,Nat.succ_mul]
    omega

def charge (s : Source) :=
  space s.p s.t s.td.nodeCount + transfers s.td s.t s.td.nodeCount

theorem space_le (s : Source) :
    space s.p s.t s.td.nodeCount ≤ 9 * (sourceBits s).length^3 := by
  let i := (sourceBits s).length
  let b := s.t+1
  have low : s.p+s.t+s.w+s.td.nodeCount+s.rows.length+5 ≤ i := source_lower s
  have slots : b ≤ i := by unfold b; omega
  have nodes : s.td.nodeCount ≤ i := by omega
  have lg := Nat.log_le_self 2 s.td.nodeCount
  have sq : i ≤ i^2 := by rw [sq]; exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  have cap := Nat.mul_le_mul (show Nat.log 2 s.td.nodeCount + 2 ≤ i by omega)
    (Nat.mul_le_mul slots (show 1+s.p ≤ i by omega))
  have kinds' := Nat.mul_le_mul (show 4*b ≤ 4*i by omega) slots
  rw [show 4*i*i = 4*i^2 by ring] at kinds'
  have width : socketBits s.p s.t ≤ 8*i^2 := by
    change 1+(3+2*b+4*b*b)+2*b+2*s.p ≤ _
    unfold b at *
    omega
  exact (Nat.add_le_add cap (Nat.mul_le_mul nodes width)).trans
    (by change i * (i*i) + i * (8*i^2) ≤ 9*i^3; ring_nf; exact le_rfl)

theorem charge_le (s : Source) : charge s ≤ 27 * (sourceBits s).length^4 := by
  let i := (sourceBits s).length
  have low : s.p+s.t+s.w+s.td.nodeCount+s.rows.length+5 ≤ i := source_lower s
  have cap : space s.p s.t s.td.nodeCount ≤ 9*i^3 := space_le s
  have move := (transfers_le s.td s.t s.td.nodeCount).trans
    (Nat.mul_le_mul (show s.td.nodeCount ≤ i by omega) (Nat.mul_le_mul_left 2 cap))
  rw [show i*(2*(9*i^3)) = 18*i^4 by ring] at move
  have cube : i^3 ≤ i^4 := Nat.pow_le_pow_right (by omega) (by decide)
  change space s.p s.t s.td.nodeCount + transfers s.td s.t s.td.nodeCount ≤ 27*i^4
  omega

def compile (s : Source) : Option Artifact := do
  let b := s.t+1
  let job := cached b
  let program ← spool b s.td.nodeCount s.w ((compactCodec b).write job.out)
  let (_,xs) ← run s.td.nodeCount s.td.nodeCount (file (beginWith s.td s.t))
  let tape := route s.rows xs
  some ⟨program ++ (commandCodec b s.w).series tape.bits,
    job.trials,s.td.nodeCount,tape.gates⟩

/-- Input includes the decomposition. Joins are allowed at any depth. -/
def driver (bits : List Bool) : Option (Reading × List Bool) := do
  let (s,tail) ← readSource bits
  let z ← compile s
  let (r,_) ← boot (s.t+1) s.td.nodeCount s.w z.program
  some (receipt (sourceBits s).length z r,tail)

variable {s : Source} {G : SimpleGraph (BitVec s.p)} {a : Input (BitVec s.p)}

theorem compile_eq (h : Admissible s G a) : compile s = some (assemble s) := by
  rw [← streamed_eq]
  simp only [compile,streamed,run_start h.valid,Option.bind_eq_bind,Option.bind_some,
    plan_visits,sockets]

theorem driver_eq (h : Admissible s G a) (tail : List Bool) :
    driver (sourceBits s ++ tail) = cold (sourceBits s ++ tail) := by
  have booted := assemble_boot h []
  simp only [List.append_nil] at booted
  rw [cold_eq h]
  simp only [driver,readSource_bits,Option.bind_eq_bind,Option.bind_some,compile_eq h,
    booted,ideal]

theorem driver_histogram (h : Admissible s G a)
    (req : (↑a.required : Set (Sym2 (BitVec s.p))) ⊆ G.edgeSet) :
    ∃ r : Reading, ∃ z : Answer,
      (∀ tail, driver (sourceBits s ++ tail) = some (r,tail)) ∧
      (∀ tail, readReply (s.t+1) s.td.nodeCount s.w (r.reply ++ tail) = some (z,tail)) ∧
      Histogram G a z ∧
      r.total + charge s ≤ coldBound s.t (sourceBits s).length + 27*(sourceBits s).length^4 := by
  obtain ⟨r,z,run',read,hist,total⟩ := cold_histogram h req
  exact ⟨r,z,fun tail => (driver_eq h tail).trans (run' tail),read,hist,
    Nat.add_le_add total (charge_le s)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.Fits.length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.Fits.next
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.conserved
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.prefix_state
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.tick_file
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.run_file
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.run_start
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.push_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.snapshot_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.prefix_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.transfers_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.space_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.charge_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.compile_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.driver_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.driver_histogram
