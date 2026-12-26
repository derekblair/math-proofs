import URMDenseMembership

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
open Assembly Sequential
variable {α V : Type} {d : ℕ}

def column (k : ℕ) (f : α → Bus d) (xs : List (Bool × α)) :=
  compact k (xs.map (fun a => (a.1,f a.2)))

def bitColumn (k : ℕ) (f : α → Bool) (xs : List (Bool × α)) : Output (Bus k) :=
  let c := column k (fun a => fun _ : Fin 1 => f a) xs
  ⟨fun i => c.value i 0,c.gates⟩

def complement (xs : List (Bool × α)) : Output (List (Bool × α)) :=
  ⟨xs.map (fun a => (Bool.xor a.1 true,a.2)),xs.length⟩

theorem column_gates (k : ℕ) (f : α → Bus d) (xs : List (Bool × α)) :
    (column k f xs).gates = xs.length*(k*(3*d)) := by
  rw [column,compact_gates,List.length_map]

theorem bitColumn_gates (k : ℕ) (f : α → Bool) (xs : List (Bool × α)) :
    (bitColumn k f xs).gates = xs.length*(k*3) := by
  simp only [bitColumn,column_gates,mul_one]

variable [LinearOrder V] [Fintype V]

def marked (E : Finset (Sym2 V)) (row : Sym2 V → α) :=
  (ordered (allPairs V)).map (fun e => (decide (e ∈ E),row e))

theorem complement_value (E : Finset (Sym2 V)) (row : Sym2 V → α) :
    (complement (marked E row)).value = marked (outside E) row := by
  simp only [complement,marked,List.map_map,Function.comp_def]
  apply congrArg (fun f : Sym2 V → Bool × α => (ordered (allPairs V)).map f)
  funext e
  have flip : Bool.xor (decide (e ∈ E)) true = decide (e ∈ outside E) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,outside_mem]
    by_cases h : e ∈ E <;> simp [h]
  rw [flip]

theorem column_value (E : Finset (Sym2 V)) (row : Sym2 V → α) (f : α → Bus d) :
    (column E.card f (marked E row)).value =
      fun i => f (row (edgeArray (numbering E) i)) := by
  let p := fun e => decide (e ∈ E)
  have order := ordered_filter E p (fun e => by simp [p])
  simp only [column,marked,List.map_map,Function.comp_def]
  exact compact_exact p (fun e => f (row e)) _ _ order

theorem bitColumn_value (E : Finset (Sym2 V)) (row : Sym2 V → α) (f : α → Bool) :
    (bitColumn E.card f (marked E row)).value =
      fun i => f (row (edgeArray (numbering E) i)) := by
  simp only [bitColumn,column_value]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.column_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.bitColumn_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.complement_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.column_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.bitColumn_value
