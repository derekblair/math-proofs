import URMSieveField

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (cells)
open Routing

/-- The first list is the remaining selector. Its vacated bits
stay on the free side throughout the scan. -/
def pullFields : List Bool → List Bool → Reader → List Bool × Reader
  | [], f, u => (f,u)
  | a::bs, f, u => pullFields bs (a::f) (nextField a u)

def readFields (s : Head) (u : Reader) : Head × Reader :=
  let z := pullFields s.live s.free u
  (⟨[],z.1⟩,{z.2 with work := z.2.work+1})

theorem readFields_step (s : Head) (u : Reader) :
    readFields s u =
      match getBit s with
      | none => (s,{u with work := u.work+1})
      | some (a,t) => readFields t (nextField a u) := by
  obtain ⟨xs,f⟩ := s
  cases xs <;> rfl

theorem pull_last (ks : List Bool) (a : Bool) (f : List Bool) (u : Reader) :
    pullFields (ks ++ [a]) f u =
      let z := pullFields ks f u
      (a::z.1,nextField a z.2) := by
  induction ks generalizing f u with
  | nil => rfl
  | cons b ks ih => exact ih (b::f) (nextField b u)

variable {m : ℕ}

/-- Exact prefix invariant. No bound or alignment is needed on
the trailing bits, which may contain all subsequent fields. -/
theorem pull_prefix (k : Bus (m+1)) (x : Bus (width m)) (j : ℕ)
    (ok : j ≤ m+1) (t f g h r : List Bool) (p : ℕ) :
    let ks := region (paddedBits k) 0 j
    let xs := region (paddedBits x) 0 ((m+1)*j)
    let u := accumulate (m+1) (paddedBits k) (fields m x) j
    ∃ b : List Bool, b.length ≤ max r.length (m+1) ∧
      pullFields ks f ⟨⟨List.ofFn (zero (m+1)),g⟩,⟨xs ++ t,h⟩,r,p⟩ =
        (ks.reverse ++ f,⟨⟨List.ofFn u.value,g⟩,⟨t,xs.reverse ++ h⟩,b,
          p+j*(21*(m+1)+5)⟩) := by
  revert ok t
  induction j with
  | zero =>
    intro ok t
    refine ⟨r,le_max_left _ _,?_⟩
    simp [pullFields,region,accumulate]
  | succ j ih =>
    intro ok t
    let y := fields m x j
    let u := accumulate (m+1) (paddedBits k) (fields m x) j
    let xs := region (paddedBits x) 0 ((m+1)*j)
    obtain ⟨b,bound,prior⟩ := ih (by omega) (List.ofFn y ++ t)
    obtain ⟨c,size,done⟩ := nextField_eq (paddedBits k j) u.value y t g
      (xs.reverse ++ h) b (p+j*(21*(m+1)+5))
    refine ⟨c,by omega,?_⟩
    unfold y at prior
    unfold y u xs at done
    simp only [region_flag,region_field m x j ok,List.append_assoc,pull_last,prior,done]
    simp only [accumulate,List.reverse_cons,List.reverse_append,List.append_assoc,
      List.singleton_append,Nat.succ_mul j,add_assoc]

theorem readFields_eq (k : Bus (m+1)) (x : Bus (width m)) (t f g h r : List Bool) (p : ℕ) :
    let u := accumulate (m+1) (paddedBits k) (fields m x) (m+1)
    ∃ b : List Bool, b.length ≤ max r.length (m+1) ∧
      readFields ⟨List.ofFn k,f⟩ ⟨⟨List.ofFn (zero (m+1)),g⟩,⟨List.ofFn x ++ t,h⟩,r,p⟩ =
        (⟨[],(List.ofFn k).reverse ++ f⟩,
          ⟨⟨List.ofFn u.value,g⟩,⟨t,(List.ofFn x).reverse ++ h⟩,b,
            p+(m+1)*(21*(m+1)+5)+1⟩) := by
  obtain ⟨b,le,hb⟩ := pull_prefix k x (m+1) le_rfl t f g h r p
  rw [region_full,region_full] at hb
  refine ⟨b,le,?_⟩
  simp only [readFields,hb]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.readFields_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.pull_last
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.pull_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.readFields_eq
