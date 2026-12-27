import URMLinkReplay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
open KeyBits KeyBits.Canon Finset

variable {α : Type} {b i j : ℕ}

/-- Keep the selected row itself for the next transition. Each conditional
copies a row of d bits at the same price as selectBus. The fallback is the
input row, so this also works when there is no default element of α. -/
def pick (d : ℕ) (test : α → Output Bool) (fallback : α) : List α → Output α
  | [] => ⟨fallback,0⟩
  | x::xs =>
    let a := pick d test fallback xs
    let h := test x
    ⟨if h.value then x else a.value,a.gates + (h.gates + 3*d)⟩

theorem pick_price (d : ℕ) (test : α → Output Bool) (fallback : α)
    (c : ℕ) (hc : ∀ x, (test x).gates = c) (xs : List α) :
    (pick d test fallback xs).gates = xs.length * (c + 3*d) := by
  induction xs with
  | nil => simp [pick]
  | cons x xs ih => simp only [pick,ih,hc,List.length_cons,Nat.succ_mul]

theorem pick_first [LinearOrder α] (d : ℕ) (test : α → Output Bool) (fallback : α)
    (xs : List α) (y : α) (ord : xs.Pairwise (· ≤ ·)) (mem : y ∈ xs)
    (yes : (test y).value = true) (least : ∀ z, (test z).value = true → y ≤ z) :
    (pick d test fallback xs).value = y := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    simp only [pick]
    rcases List.mem_cons.mp mem with eq|inside
    · subst x
      rw [if_pos yes]
    · by_cases hit : (test x).value = true
      · rw [if_pos hit,le_antisymm (head y inside) (least x hit)]
      · rw [if_neg hit]
        exact ih tail inside

def selectRow (x : Row b i j) : Output (Row b i j) :=
  let y := readRow b i j ((rowField b i j).bits x)
  let z := pick (rowWidth b i j) (candidate y.value) x (bank b i j)
  ⟨z.value,y.gates + z.gates⟩

theorem select_spec (x : Row b i j) :
    selectRow x = ⟨canonical x,price b i j⟩ := by
  letI := RowOrder.order b i j
  have len : (bank b i j).length = Fintype.card (Row b i j) := by simp [bank,rows]
  let y := Summary.Bits.decode x
  have result : (pick (rowWidth b i j) (candidate y) x (bank b i j)).value = canonical x := by
    refine pick_first _ _ _ _ _ (pairwise_sort (rows b i j) (· ≤ ·)) ?_ ?_ ?_
    · simp [bank,rows]
    · exact (candidate_iff x _).mpr (min'_mem _ (presentations_nonempty x))
    · intro z hz
      exact min'_le (presentations x) z ((candidate_iff x z).mp hz)
  have cost := pick_price (rowWidth b i j) (candidate y) x _ (candidate_gates y) (bank b i j)
  rw [len] at cost
  dsimp only [y] at result cost
  simp only [selectRow,readRow_spec,result,cost,price]

def representative (u : State b) : Output (State b) :=
  let z := selectRow u.2.2
  ⟨⟨u.1,u.2.1,z.value⟩,z.gates⟩

theorem representative_spec (u : State b) :
    representative u = ⟨labelOf u,costOf (labelOf u)⟩ := by
  simp only [representative,select_spec,labelOf,key,costOf]

/-- Encoding the control key reproduces both the bits and the price
of the assembler's circuit on this payload. -/
theorem representative_bits (u : State b) :
    let z := representative u
    Output.mk (encodeKey z.value) z.gates = render (payload u) := by
  simp only [representative_spec,render_spec]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.pick_price
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.pick_first
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.select_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.representative_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.representative_bits
