import URMForestScore

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {d m : ℕ} {V : Type} [LinearOrder V] [Fintype V]

/-- Equality at the endpoint ports is computed once for all queries. -/
def start (u : Port m → Bus d) : Output (Links m) :=
  ⟨fun x y => (equalWord (u x) (u y)).value,∑ x, ∑ y, (equalWord (u x) (u y)).gates⟩

def indices (m : ℕ) := List.ofFn (fun i : Fin m => i)

theorem index_mem (i : Fin m) : i ∈ indices m := List.mem_ofFn.mpr ⟨i,rfl⟩

def probe (a : Links m) (z : Fin m → Bus (d+1)) (i : Fin m) : Output Bool :=
  let h := precedes z i
  let t := cascade a (fun j => (h j).value) (indices m)
  ⟨Bool.xor (t.value (i,false) (i,true)) true,(∑ j, (h j).gates)+t.gates+1⟩

def mask (u : Port m → Bus d) (z : Fin m → Bus (d+1)) : Output (Fin m → Bool) :=
  let a := start u
  let f := probe a.value z
  ⟨fun i => (f i).value,a.gates + ∑ i, (f i).gates⟩

def price (m d : ℕ) :=
  (m*2)*(m*2)*(2*d+1) + m*(m*(6*(d+1)+1) + m*((m*2)*(m*2)*5) + 1)

theorem mask_gates (u : Port m → Bus d) (z : Fin m → Bus (d+1)) :
    (mask u z).gates = price m d := by
  simp only [mask,probe,start,equalWord_gates,precedes_gates,cascade_gates,indices,
    List.length_ofFn,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Port,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,price]
  <;> ring

/-- The endpoint words need only encode equality. The mask identifies
the actual retained occurrences, including unselected ones. -/
theorem mask_spec (p : Fin m → V × V) (w : Fin m → Weight)
    (u : Port m → Bus d) (labels : ∀ x y, u x = u y ↔ endpoint p x = endpoint p y)
    (fit : ∀ i, (ofLex (w i)).1 < 2^d) (i : Fin m) :
    (mask u (fun j => word d (w j))).value i = true ↔
      i ∈ accepted p w (fun e => e ∈ (univ : Finset (Fin m))) := by
  have init (x y : Port m) : (start u).value x y = true ↔ endpoint p x = endpoint p y :=
    (equalWord_spec (u x) (u y)).trans (labels x y)
  let flag := fun j => (precedes (fun e => word d (w e)) i j).value
  have eq : enabled flag (indices m) = (fun j => priority w i < priority w j) := by
    funext j
    exact propext ((and_iff_right (index_mem j)).trans (precedes_spec w fit i j))
  have paths := cascade_spec p (start u).value init flag (indices m) (i,false) (i,true)
  rw [eq] at paths
  have flip (x : Bool) : Bool.xor x true = true ↔ ¬ x = true := by cases x <;> decide
  rw [accepted_iff]
  exact (flip _).trans (not_congr paths)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.index_mem
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.mask_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.mask_spec
