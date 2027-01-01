import URMSieveLoopField

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop
open Forest.Stream.Returns (Head putBit getBit)

/-- The action count depends only on the selector and accumulator
lengths. Each right pop succeeds or pads without an extra transition. -/
theorem scan (h : Head) (u : Reader) (a c : Bool) :
    let z := readFields h u
    ∃ p, Path (wait h u a c) (h.live.length*(13*u.acc.live.length+3)+1)
      p (finish z.1 z.2) ∧ u.work+p = z.2.work := by
  obtain ⟨ks,f⟩ := h
  induction ks generalizing f u a c with
  | nil =>
    have go : step (wait ⟨[],f⟩ u a c) = some (1,finish ⟨[],f⟩ u) := rfl
    simp only [List.length_nil,zero_mul,zero_add]
    exact ⟨1,Path.cons go (Path.nil _),rfl⟩
  | cons b bs ih =>
    let k : Head := ⟨bs,b::f⟩
    have go : step (wait ⟨b::bs,f⟩ u a c) =
        some (3,.active k b (Shuttle.start u.acc u.tape u.spare false)) := rfl
    obtain ⟨next,p,part,cost,len⟩ := field_path k b u
    obtain ⟨q,tail,paid⟩ := ih (f:=b::f) (u:=nextField b u) (a:=b) (c:=next)
    change (nextField b u).work+q = (readFields k (nextField b u)).2.work at paid
    rw [len] at tail
    have tr := Path.cons go (part.join tail)
    have num : 1+(13*u.acc.live.length+2+(bs.length*(13*u.acc.live.length+3)+1)) =
        (b::bs).length*(13*u.acc.live.length+3)+1 := by
      rw [List.length_cons,Nat.succ_mul bs.length]
      omega
    rw [num] at tr
    refine ⟨3+(p+q),tr,?_⟩
    change u.work+(3+(p+q)) = (readFields k (nextField b u)).2.work
    rw [← paid,cost]
    omega

def remaining : State → ℕ
  | .active h .. => h.live.length+1
  | .done .. => 0

def inside : State → ℕ
  | .active _ a x => Shuttle.rank (.joint true a) x
  | .done .. => 0

theorem step_lt {x y : State} {p : ℕ} (go : step x = some (p,y)) :
    remaining y < remaining x ∨ (remaining y = remaining x ∧ inside y < inside x) := by
  cases x with
  | done => cases go
  | active h a s =>
    cases e : Shuttle.step (.joint true a) s with
    | none =>
      obtain ⟨ks,f⟩ := h
      cases ks <;> simp only [step,e,getBit] at go <;> cases go <;>
        left <;> simp only [remaining,List.length_cons,List.length_nil] <;> omega
    | some pair =>
      obtain ⟨q,t⟩ := pair
      simp only [step,e] at go
      cases go
      exact Or.inr ⟨rfl,Shuttle.step_lt e⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.scan
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.step_lt
