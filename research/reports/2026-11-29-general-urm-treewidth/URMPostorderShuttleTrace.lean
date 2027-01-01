import URMPostorderShuttleJobs

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle

open URMTreewidth Pins
variable {p t d : ℕ}

/-- Observe the slot instructions of one job independently of the
width and height computations. An edge uses the same file twice. -/
def arity : NiceTD (BitVec p) → ℕ
  | .leaf | .join _ _ => 0
  | .introV _ _ | .forgetV _ _ => 1
  | .introE _ _ _ => 2

def due : Pending.Jobs p t → ℕ
  | [] => 0
  | (td,_)::js => calls td + due js

def current : Pending.Jobs p t → ℕ
  | [] => 0
  | (td,_)::_ => arity td

theorem debit (u : Pending.State p t) :
    current u.1 + due (Pending.step u).1 = due u.1 ∧ current u.1 ≤ 2 := by
  rcases u with ⟨_|⟨⟨td,r⟩,js⟩,xs⟩
  · exact ⟨rfl,Nat.zero_le _⟩
  cases td <;> simp only [Pending.step]
  all_goals try split
  all_goals simp [current,due,calls,arity,add_assoc,add_left_comm]

/-- Read the arity from the same serialized head as the transition.
This observation does not change the job stack or socket output. -/
def observe (d : ℕ) (u : Pending.File p t) : Option ℕ := do
  if u.1.isEmpty then return 0
  let (td,_) ← readTree p d u.1
  return arity td

theorem observe_eq {u : Pending.State p t} (h : Pending.remaining u.1 ≤ d) :
    observe d (Pending.file u) = some (current u.1) := by
  rcases u with ⟨_|⟨⟨td,r⟩,js⟩,xs⟩
  · rfl
  have small : td.nodeCount ≤ d := (Nat.le_add_right _ (Pending.remaining js)).trans h
  have ne : ∀ rest, (treeBits td ++ rest).isEmpty = false := by intro rest; cases td <;> rfl
  simp only [observe,Pending.file,Pending.push,List.append_assoc,ne,Bool.false_eq_true,
    ite_false,readTree_bits td small,Option.bind_eq_bind,Option.bind_some,current]
  rfl

def meter (d : ℕ) : ℕ → Pending.File p t → Option ℕ
  | 0,_ => some 0
  | n+1,u => do
    let k ← observe d u
    let v ← tick d u
    let z ← meter d n v
    return k+z

theorem meter_prefix {G : SimpleGraph (BitVec p)} {u : Pending.State p t}
    (n : ℕ) (h : ready G u.1) (le : Pending.remaining u.1 + u.2.length ≤ d) :
    ∃ k, meter d n (Pending.file u) = some k ∧ k ≤ 2*n ∧
      k + due (Pending.pump n u).1 = due u.1 := by
  induction n generalizing u with
  | zero => exact ⟨0,rfl,le_rfl,zero_add _⟩
  | succ n ih =>
    have small : Pending.remaining u.1 ≤ d := (Nat.le_add_right _ _).trans le
    obtain ⟨k,hk,bound,eq⟩ := ih (u := Pending.step u) (ready_step h)
      ((Pending.conserved u).le.trans le)
    have one := debit u
    simp only [meter,observe_eq (u := u) small,tick_file (u := u) h small,
      Option.bind_eq_bind,Option.bind_some,hk,Pending.pump]
    exact ⟨_,rfl,by omega,by omega⟩

theorem meter_total {td : NiceTD (BitVec p)} {G : SimpleGraph (BitVec p)}
    (h : td.RootValid G t) :
    meter td.nodeCount td.nodeCount (Pending.file (Pending.beginWith td t)) = some (calls td) := by
  have ok : ready G (Pending.beginWith td t).1 :=
    ⟨h.1,⟨fun _ => 0,by simp [Holds,h.2.1,blank]⟩,trivial⟩
  obtain ⟨k,run',_,e⟩ := meter_prefix (u := Pending.beginWith td t) (d := td.nodeCount)
    td.nodeCount ok (by simp [Pending.beginWith,Pending.remaining])
  rw [Pending.finish h] at e
  simp only [Pending.beginWith,due,Nat.add_zero] at e
  exact e ▸ run'

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.debit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.observe_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.meter_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.meter_total
