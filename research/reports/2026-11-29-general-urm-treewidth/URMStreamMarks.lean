import URMStreamPrice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks
open KeyBits Linker.Template Sequential
variable {α : Type}

/-- Push the initial stop before scanning the header. Each one pushes
one more bit. Return the unread input and the number of input bits
examined. The second result counts the pushes above the stop. -/
def save : List Bool → List Bool → Readout (List Bool) × ℕ
  | [], stack => (⟨stack,[],0⟩,0)
  | false::s, stack => (⟨stack,s,1⟩,0)
  | true::s, stack =>
    let z := save s (true::stack)
    (⟨z.1.value,z.1.rest,z.1.reads+1⟩,z.2+1)

theorem save_tag (j : ℕ) (s tail : List Bool) (i : ℕ) (bottom : List Bool) :
    save (tag j s ++ tail) (tag i bottom) = (⟨tag (i+j) bottom,s ++ tail,j+1⟩,j) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    have step : save (tag j s ++ tail) (true::tag i bottom) =
        (⟨tag (i+(j+1)) bottom,s ++ tail,j+1⟩,j) := by
      rw [show i+(j+1) = i+1+j by omega]
      exact ih (i+1)
    simp only [tag,List.cons_append,save,step]

abbrev Field (α : Type) := List Bool → Tally (Readout α)

/-- Pop and branch before every item, including the final failed
test. A nested reader gets its own stack. The outer stack is passed
unchanged across the item, regardless of the length of its body. -/
def drain (item : Field α) : List Bool → List Bool → Tally (Readout (List α))
  | [], s => ⟨⟨[],s,0⟩,0,0,0⟩
  | false::_, s => ⟨⟨[],s,0⟩,0,1,1⟩
  | true::stack, s =>
    let a := item s
    let z := drain item stack a.value.rest
    ⟨⟨a.value.value::z.value.value,z.value.rest,a.value.reads+z.value.reads⟩,
      a.gates+z.gates,a.traffic+z.traffic+1,a.control+z.control+1⟩

def batch (item : Field α) (s : List Bool) : Tally (Readout (List α)) :=
  let a := save s [false]
  let z := drain item a.1.value a.1.rest
  ⟨⟨z.value.value,z.value.rest,a.1.reads+z.value.reads⟩,
    z.gates,a.2+1+z.traffic,a.1.reads+z.control⟩

/-- The three functions give gates, framing and carry tests, and
header bits respectively. Each header bit adds two stack transfers
and a pop test in addition to the original framing decision. -/
def Exact (p : Codec α) (item : Field α) (g c h : α → ℕ) (x : α) : Prop :=
  ∀ tail : List Bool, item (p.write x ++ tail) =
    ⟨⟨x,tail,(p.write x).length⟩,g x,2*h x,c x+h x⟩

theorem drain_eq (p : Codec α) (item : Field α) (g c h : α → ℕ) (xs : List α)
    (ok : ∀ x ∈ xs, Exact p item g c h x) (tail : List Bool) :
    drain item (tag xs.length []) (xs.flatMap p.write ++ tail) =
      ⟨⟨xs,tail,(xs.flatMap p.write).length⟩,(xs.map g).sum,
        xs.length+1+2*(xs.map h).sum,listPrice c xs+(xs.map h).sum⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have first := ok x (by simp)
    have more := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    unfold Exact at first
    simp only [List.length_cons,tag,List.flatMap_cons,List.append_assoc,drain,first,more,
      List.length_append,listPrice,List.map_cons,List.sum_cons] <;> congr 1 <;> omega

theorem batch_eq (p : Codec α) (item : Field α) (g c h : α → ℕ) (xs : List α)
    (ok : ∀ x ∈ xs, Exact p item g c h x) :
    Exact (series p) (batch item) (fun ys => (ys.map g).sum) (listPrice c) (listPrice h) xs := by
  intro tail
  have head := save_tag xs.length (xs.flatMap p.write) tail 0 []
  simp only [Nat.zero_add,tag] at head
  simp only [batch,series,head,drain_eq p item g c h xs ok,tag_length,listPrice]
    <;> congr 1 <;> omega

theorem header_bound (p : Codec α) (h : α → ℕ)
    (ok : ∀ x, h x ≤ (p.write x).length) (xs : List α) :
    listPrice h xs ≤ ((series p).write xs).length := by
  simp only [listPrice,series,tag_length,List.length_flatMap]
  exact Nat.add_le_add_left (List.sum_le_sum fun x _ => ok x) _

theorem zero_sum (xs : List α) : (xs.map (fun _ => (0 : ℕ))).sum = 0 := by
  induction xs <;> simp_all only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,zero_add]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.save_tag
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.drain_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.batch_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.header_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.zero_sum
