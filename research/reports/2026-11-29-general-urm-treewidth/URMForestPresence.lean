import URMForestNumbered

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset KeyBits.Canon
variable {v m d : ℕ}

/-- Test every position, including disabled ones. Inputs are the mask
bits and rank words on the original scale, before row renumbering. -/
def present (a : Fin m → Bool) (r : Fin m → Bus d) (x : Bus d) : Output Bool :=
  chain (fun i =>
    let h := equalWord (r i) x
    ⟨a i && h.value,h.gates+1⟩) (indices m)

theorem present_gates (a : Fin m → Bool) (r : Fin m → Bus d) (x : Bus d) :
    (present a r x).gates = m*(2*d+3) := by
  let p := fun i => (⟨a i && (equalWord (r i) x).value,(equalWord (r i) x).gates+1⟩ : Output Bool)
  have cost : ∀ i, (p i).gates = 2*d+1+1 := by
    intro i
    simp only [p,equalWord_gates]
  have h := chain_gates p (indices m) (2*d+1+1) cost
  rw [indices,List.length_ofFn] at h
  exact h

theorem present_iff (s : Finset (Fin m)) (r : Fin m → ℕ)
    (fit : ∀ i, r i < 2^d) (k : ℕ) (hk : k < 2^d) :
    (present (fun i => decide (i ∈ s)) (fun i => digits d (r i)) (digits d k)).value = true ↔
      k ∈ s.image r := by
  have same (i : Fin m) : digits d (r i) = digits d k ↔ r i = k := by
    constructor
    · intro h
      have a := congrArg (number d) h
      rw [number_digits _ _ (fit i),number_digits _ _ hk] at a
      exact a
    · exact congrArg (digits d)
  simp only [present,chain_iff,index_mem,true_and,Bool.and_eq_true,decide_eq_true_eq,
    equalWord_spec,same,mem_image]

/-- Terminal and occurrence masks are independent. Either kind of pin
can keep a class alive, even if the other kind has disappeared. -/
def visibleAt (T : Finset (Fin v)) (H : Finset (Fin m)) (u : Fin v → ℕ)
    (w : Fin m → Weight) (d k : ℕ) : Output Bool :=
  let a := present (fun i => decide (i ∈ T)) (fun i => digits d (u i)) (digits d k)
  let c := present (fun i => decide (i ∈ H)) (fun i => digits d (ofLex (w i)).1) (digits d k)
  ⟨a.value || c.value,a.gates+c.gates+1⟩

theorem visibleAt_gates (T : Finset (Fin v)) (H : Finset (Fin m)) (u : Fin v → ℕ)
    (w : Fin m → Weight) (d k : ℕ) :
    (visibleAt T H u w d k).gates = (v+m)*(2*d+3)+1 := by
  simp only [visibleAt,present_gates,add_mul]

theorem visibleAt_iff (T : Finset (Fin v)) (H : Finset (Fin m)) (u : Fin v → ℕ)
    (w : Fin m → Weight) (hu : ∀ x, u x < 2^d) (hw : ∀ i, (ofLex (w i)).1 < 2^d)
    (k : ℕ) (hk : k < 2^d) :
    (visibleAt T H u w d k).value = true ↔
      k ∈ URMForestLift.Reduction.Output.values T H u w := by
  simp only [visibleAt,Bool.or_eq_true,present_iff T u hu k hk,
    present_iff H (fun i => (ofLex (w i)).1) hw k hk,
    URMForestLift.Reduction.Output.values,mem_union]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.present_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.present_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.visibleAt_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.visibleAt_iff
