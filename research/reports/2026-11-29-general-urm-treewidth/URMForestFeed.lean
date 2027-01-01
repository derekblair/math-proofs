import URMForestSlots

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open RowJoin
variable {b n k m d : ℕ}

/-- Interpret the low bit as the unselected flag. Reading the high
bits as a natural number specifies the bus interface to compression. -/
def readScores (z : Fin m → Bus (d+1)) (i : Fin m) : Weight :=
  toLex (number d (fun j => z i j.succ),z i 0)

theorem readScores_eq (w : Fin m → Weight) (z : Fin m → Bus (d+1))
    (hz : z = fun i => word d (w i)) (fit : ∀ i, (ofLex (w i)).1 < 2^d) :
    readScores z = w := by
  subst z
  funext i
  simp only [readScores,word,Fin.cases_succ,Fin.cases_zero,number_digits _ _ (fit i)] <;> rfl

/-- For forget and join the ranks are given. Only the low bits need
gates. The occurrence order is fixed by the slot layout. -/
def copyWords (d : ℕ) (r : Fin m → ℕ) (sel : Fin m → Bool) :
    Output (Fin m → Bus (d+1)) :=
  ⟨fun i => Fin.cases (Bool.xor (sel i) true) (digits d (r i)),m⟩

theorem copyWords_spec (d : ℕ) (r : Fin m → ℕ) (sel : Fin m → Bool) :
    (copyWords d r sel).value = fun i => word d (toLex (r i,!(sel i))) := by
  have flip (x : Bool) : Bool.xor x true = (!x) := by cases x <;> rfl
  simp only [copyWords,word,flip] <;> rfl

theorem copyWords_gates (d : ℕ) (r : Fin m → ℕ) (sel : Fin m → Bool) :
    (copyWords d r sel).gates = m := rfl

variable (a c : Fin b → Bool) (u : V b n k → ℕ) (w : Fin m → Weight)
    (p : Fin m → V b n k × V b n k) (old : Finset (V b n k))
    (z : Output (Fin m → Bus (slotDepth b (b+(n+k)) m + 1)))

theorem feed_fit (hz : z.value = fun i => word (slotDepth b (b+(n+k)) m) (w i))
    (h : ∀ i, (ofLex (w i)).1 ≤ b+m) : readScores z.value = w :=
  readScores_eq w z.value hz (fun i => (h i).trans_lt (fits_word b (b+(n+k)) m))

/-- The circuit output supplies the scores to the scan and its
continuation. The reference weights occur only in proof arguments. -/
def feed (hz : z.value = fun i => word (slotDepth b (b+(n+k)) m) (w i))
    (h : ∀ i, (ofLex (w i)).1 ≤ b+m) :=
  have ok : ∀ i, (ofLex (readScores z.value i)).1 ≤ b+m := by
    rw [feed_fit (b := b) (n := n) (k := k) w z hz h]
    exact h
  let out := slots a c u (readScores z.value) p old ok
  (⟨out.value,out.gates+z.gates⟩ : Output (Option (URMForestLift.Reduction.Output.Entry b)))

theorem feed_eq (hz : z.value = fun i => word (slotDepth b (b+(n+k)) m) (w i))
    (h : ∀ i, (ofLex (w i)).1 ≤ b+m) (hu : ∀ x, u x ≤ b+m) :
    feed a c u w p old z hz h =
      ⟨scanSlots a c u w p old,slotPrice b (b+(n+k)) m + z.gates⟩ := by
  have eq := feed_fit (b := b) (n := n) (k := k) w z hz h
  have ok : ∀ i, (ofLex (readScores z.value i)).1 ≤ b+m := by rw [eq]; exact h
  have run := slots_eq a c u (readScores z.value) p old ok hu
  simp only [feed,run]
  rw [eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.readScores_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.copyWords_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.copyWords_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.feed_fit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.feed_eq
