import URMStreamMarks

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head
open KeyBits Sequential
variable {α : Type}

/-- The head is at the first free cell. The live prefix to its left
is stored nearest first. The right list starts under the head and
has an implicit blank extension. A pop leaves its old bit on tape. -/
structure Trip (α : Type) where
  result : Tally (Readout α)
  left : List Bool
  right : List Bool
  moves : ℕ

/-- The contract allows dirty cells on the right and an arbitrary
caller prefix. Only this tape's moves are counted here. -/
structure Device (f : Marks.Field α) where
  run : List Bool → List Bool → List Bool → Trip α
  agrees : ∀ l r s, (run l r s).result = f s
  restores : ∀ l r s, (run l r s).left = l
  steps : ∀ l r s, (run l r s).moves = (f s).traffic

def direct (f : Marks.Field α) (free : ∀ s, (f s).traffic = 0) : Device f where
  run l r s := ⟨f s,l,r,0⟩
  agrees _ _ _ := rfl
  restores _ _ _ := rfl
  steps _ _ s := (free s).symm

/-- Overwrite one cell and move right on each mark. The stop is
written by the caller before the first input bit is inspected. -/
def fill : List Bool → List Bool → List Bool → (Readout (List Bool) × ℕ) × List Bool
  | [], l, r => ((⟨l,[],0⟩,0),r)
  | false::s, l, r => ((⟨l,s,1⟩,0),r)
  | true::s, l, r =>
    let a := fill s (true::l) r.tail
    ((⟨a.1.1.value,a.1.1.rest,a.1.1.reads+1⟩,a.1.2+1),a.2)

theorem fill_eq (s l r : List Bool) : (fill s l r).1 = save s l := by
  induction s generalizing l r with
  | nil => rfl
  | cons x s ih =>
    cases x <;> simp only [fill,save,ih]

/-- Even a truncated header has a protected stop on the scratch
tape. No item parser can pop a caller's bit. -/
theorem saved_shape (s : List Bool) :
    ∃ j : ℕ, ∀ (i : ℕ) (l : List Bool), (save s (tag i l)).1.value = tag (i+j) l := by
  induction s with
  | nil => exact ⟨0,fun _ _ => rfl⟩
  | cons x s ih =>
    cases x with
    | false => exact ⟨0,fun _ _ => rfl⟩
    | true =>
      obtain ⟨j,h⟩ := ih
      refine ⟨j+1,fun i l => ?_⟩
      rw [show i+(j+1) = i+1+j by omega]
      exact h (i+1) l

variable {f : Marks.Field α}

/-- Move left and read before dispatching an item. Resume on the
actual tape returned by the inner device. The termination measure
uses the restoration proof and is absent from the input. -/
def pop (d : Device f) : List Bool → List Bool → List Bool → Trip (List α)
  | [], r, s => ⟨⟨⟨[],s,0⟩,0,0,0⟩,[],r,0⟩
  | false::l, r, s => ⟨⟨⟨[],s,0⟩,0,1,1⟩,l,false::r,1⟩
  | true::l, r, s =>
    let a := d.run l (true::r) s
    let z := pop d a.left a.right a.result.value.rest
    let u := a.result
    let v := z.result
    ⟨⟨⟨u.value.value::v.value.value,v.value.rest,u.value.reads+v.value.reads⟩,
        u.gates+v.gates,u.traffic+v.traffic+1,u.control+v.control+1⟩,
      z.left,z.right,a.moves+z.moves+1⟩
termination_by l _ _ => l.length
decreasing_by
  change (d.run l (true::r) s).left.length < (true::l).length
  rw [d.restores l (true::r) s]
  exact Nat.lt_succ_self _

theorem pop_eq (d : Device f) (j : ℕ) (l r s : List Bool) :
    let a := pop d (tag j l) r s
    let z := drain f (tag j []) s
    a.result = z ∧ a.left = l ∧ a.moves = z.traffic := by
  induction j generalizing r s with
  | zero => simp only [tag,pop,drain] <;> exact ⟨rfl,rfl,rfl⟩
  | succ j ih =>
    have sub := ih (d.run (tag j l) (true::r) s).right (f s).value.rest
    simp only [tag,pop,drain,Device.restores,Device.agrees,Device.steps,
      sub.1,sub.2.1,sub.2.2] <;> exact ⟨rfl,rfl,rfl⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head.fill_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head.saved_shape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head.pop_eq
