import URMForestMask
import URMCanonTests

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {m d : ℕ} {V : Type} [LinearOrder V] [Fintype V]

/-- The low bit is zero on a required occurrence. Charge both NOTs,
the AND and the OR against the remaining failures. -/
def loss (z : Fin m → Bus (d+1)) (a : Fin m → Bool) : Output Bool :=
  KeyBits.Canon.chain
    (fun i => ⟨Bool.xor (z i 0) true && Bool.xor (a i) true,3⟩) (indices m)

def test (u : Port m → Bus d) (z : Fin m → Bus (d+1)) : Output ((Fin m → Bool) × Bool) :=
  let a := mask u z
  let h := loss z a.value
  ⟨(a.value,Bool.xor h.value true),a.gates+h.gates+1⟩

theorem loss_iff (z : Fin m → Bus (d+1)) (a : Fin m → Bool) :
    (loss z a).value = true ↔ ∃ i, z i 0 = false ∧ ¬ a i = true := by
  have flip (x : Bool) : Bool.xor x true = true ↔ x = false := by cases x <;> decide
  have inv (x : Bool) : ¬ x = true ↔ x = false := by cases x <;> decide
  simp only [loss,KeyBits.Canon.chain_iff,index_mem,true_and,Bool.and_eq_true,flip,inv]

def testPrice (m d : ℕ) := price m d + m*4 + 1

theorem test_gates (u : Port m → Bus d) (z : Fin m → Bus (d+1)) :
    (test u z).gates = testPrice m d := by
  have cost (a : Fin m → Bool) : (loss z a).gates = m*4 := by
    let lostAt := fun i => (⟨Bool.xor (z i 0) true && Bool.xor (a i) true,3⟩ : Output Bool)
    have h := KeyBits.Canon.chain_gates lostAt (indices m) 3 (fun _ => rfl)
    rw [indices,List.length_ofFn] at h
    exact h
  simp only [test,mask_gates,cost,testPrice]

theorem test_spec (p : Fin m → V × V) (w : Fin m → Weight)
    (u : Port m → Bus d) (labels : ∀ x y, u x = u y ↔ endpoint p x = endpoint p y)
    (fit : ∀ i, (ofLex (w i)).1 < 2^d) :
    let z := test u (fun j => word d (w j))
    let kept := accepted p w (fun e => e ∈ (univ : Finset (Fin m)))
    (∀ i, z.value.1 i = true ↔ i ∈ kept) ∧
    (z.value.2 = true ↔ ∀ i, (ofLex (w i)).2 = false → i ∈ kept) := by
  have ok := mask_spec p w u labels fit
  have flip (x : Bool) : Bool.xor x true = true ↔ ¬ x = true := by cases x <;> decide
  refine ⟨ok,?_⟩
  have low (x : Weight) : word d x 0 = (ofLex x).2 := rfl
  simp only [test,flip,loss_iff,low,ok]
  constructor
  · intro clear i hi
    by_contra lost
    exact clear ⟨i,hi,lost⟩
  · rintro keep ⟨i,hi,lost⟩
    exact lost (keep i hi)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.loss_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.test_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.test_spec
