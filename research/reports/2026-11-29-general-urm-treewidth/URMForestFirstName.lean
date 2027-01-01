import URMForestDelete

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset KeyBits.Canon
variable {n : ℕ}

/-- The enable is independent of the identifier bits. In particular
an enabled zero is different from the empty mask. -/
def firstName (d : ℕ) (a : Bus n) : Output (Bool × Bus d) :=
  let anyHit := chain (fun i => ⟨a i,0⟩) (indices n)
  let name := readHit a (fun i => digits d i.val)
  ⟨(anyHit.value,name.value),anyHit.gates+name.gates⟩

def firstPrice (n d : ℕ) := n*(1+3*d)

theorem firstName_gates (d : ℕ) (a : Bus n) :
    (firstName d a).gates = firstPrice n d := by
  have bits := chain_gates (fun i => ⟨a i,0⟩) (indices n) 0 (fun _ => rfl)
  rw [firstPrice,Nat.mul_add]
  simp only [firstName,readHit_gates,bits]
  rw [indices,List.length_ofFn] <;> rfl

theorem firstName_none (d : ℕ) (a : Bus n) (miss : ∀ i, ¬ a i = true) :
    (firstName d a).value = nameCommand d (none : Option (Fin n)) := by
  have off : (chain (fun i => ⟨a i,0⟩) (indices n)).value = false := by
    have isOff (b : Bool) : (¬ b = true) → b = false := by cases b <;> decide
    apply isOff
    rintro h
    obtain ⟨i,_,hi⟩ := (chain_iff (fun i => ⟨a i,0⟩) (indices n)).mp h
    exact miss i hi
  have empty (xs : List (Fin n)) :
      (chooseBits (fun i => ⟨a i,0⟩) (fun i => digits d i.val) xs).value = zero d := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp only [chooseBits,selectBus_spec,if_neg (miss i),ih]
  exact Prod.ext off (empty (univ.sort (· ≤ ·)))

theorem firstName_some (d : ℕ) (a : Bus n) (x : Fin n) (hit : a x = true)
    (least : ∀ j, a j = true → x ≤ j) :
    (firstName d a).value = nameCommand d (some x) := by
  have onBit : (chain (fun i => ⟨a i,0⟩) (indices n)).value = true :=
    (chain_iff (fun i => ⟨a i,0⟩) (indices n)).mpr ⟨x,index_mem x,hit⟩
  exact Prod.ext onBit (chooseBits_min (fun i => ⟨a i,0⟩) (fun i => digits d i.val)
    (univ.sort (· ≤ ·)) x (pairwise_sort univ (· ≤ ·)) (by simp) hit least)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.firstName_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.firstName_none
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.firstName_some
