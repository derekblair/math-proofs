import URMCanonTests

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
variable {b n m : ℕ}

def sumOrder (n m : ℕ) : LinearOrder (Fin n ⊕ Fin m) :=
  let f : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  LinearOrder.lift' f f.injective

def permOrder (n : ℕ) : LinearOrder (Equiv.Perm (Fin n)) :=
  letI := RowOrder.vector n (inferInstance : LinearOrder (Fin n))
  LinearOrder.lift' (fun f : Equiv.Perm (Fin n) => (⇑f : Fin n → Fin n))
    (fun _ _ h => Equiv.ext (congrFun h))

abbrev Renaming (n m : ℕ) := Equiv.Perm (Fin n) × Equiv.Perm (Fin m)

/-- The candidate is pulled back to the input naming by fixed wires.
All bag positions, including inactive ones, stay in place. -/
def trial (x y : Numbered b n m) (r : Renaming n m) : Output Bool :=
  let a := checkField (inferInstance : LinearOrder (Fin b)) x.active y.active
  let d := checkField (inferInstance : LinearOrder (Fin b)) x.covered y.covered
  let e := checkField (RowOrder.pair (inferInstance : LinearOrder (Fin m)) (sumOrder b n))
    (fun p => x.incidence (r.2 p.1) (p.2.map id r.1)) (fun p => y.incidence p.1 p.2)
  let s := checkField (inferInstance : LinearOrder (Fin m)) (fun i => x.selected (r.2 i)) y.selected
  let o := checkField (RowOrder.pair (sumOrder b m) (sumOrder b m))
    (fun p => x.le (p.1.map id r.2) (p.2.map id r.2)) (fun p => y.le p.1 p.2)
  ⟨a.value && (d.value && (e.value && (s.value && o.value))),
    a.gates+d.gates+e.gates+s.gates+o.gates+4⟩

def trialPrice (b n m : ℕ) := 2*(2*b + m*(b+n) + m + (b+m)*(b+m)) + 9

theorem trial_iff (x y : Numbered b n m) (r : Renaming n m) :
    (trial x y r).value = true ↔ agrees x y r.1 r.2 := by
  have pairs {A B : Type} (p : A × B → Prop) : (∀ z, p z) ↔ ∀ i j, p (i,j) :=
    ⟨fun h i j => h (i,j),fun h z => h z.1 z.2⟩
  simp only [trial,Bool.and_eq_true,checkField_iff,pairs,agrees]

theorem trial_gates (x y : Numbered b n m) (r : Renaming n m) :
    (trial x y r).gates = trialPrice b n m := by
  simp only [trial,checkField_gates,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,trialPrice]
  ring

def orbitTest (x y : Numbered b n m) : Output Bool :=
  existsBit (RowOrder.pair (permOrder n) (permOrder m)) (trial x y)

theorem orbitTest_iff (x y : Numbered b n m) :
    (orbitTest x y).value = true ↔ sameKey x y = true := by
  simp only [orbitTest,existsBit_iff,trial_iff,sameKey,decide_eq_true_eq]
  exact ⟨fun ⟨r,h⟩ => ⟨r.1,r.2,h⟩,fun ⟨f,g,h⟩ => ⟨(f,g),h⟩⟩

theorem orbitTest_gates (x y : Numbered b n m) :
    (orbitTest x y).gates = Fintype.card (Renaming n m) * (trialPrice b n m+1) := by
  exact existsBit_gates (RowOrder.pair (permOrder n) (permOrder m))
    (trial x y) (trialPrice b n m) (trial_gates x y)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.trial_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.trial_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.orbitTest_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.orbitTest_gates
