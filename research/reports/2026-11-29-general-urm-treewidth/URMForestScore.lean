import URMForestMatrix
import URMRadixScore

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
variable {d m : ℕ}

abbrev Weight := ℕ ×ₗ Bool

/-- The low bit gives precedence to an unselected occurrence. -/
def word (d : ℕ) (x : Weight) : Bus (d+1) :=
  Fin.cases (ofLex x).2 (digits d (ofLex x).1)

theorem word_value (x : Weight) (h : (ofLex x).1 < 2^d) :
    number (d+1) (word d x) = bit (ofLex x).2 + 2*(ofLex x).1 := by
  simp only [number,word,Fin.cases_zero,Fin.cases_succ,number_digits _ _ h]

theorem word_le (x y : Weight) (hx : (ofLex x).1 < 2^d) (hy : (ofLex y).1 < 2^d) :
    (wins d (word d y) (word d x)).value = true ↔ x ≤ y := by
  have top (a b : ℤ) : a = max a b ↔ b ≤ a :=
    ⟨fun h => (le_max_right a b).trans h.ge,fun h => (max_eq_left h).symm⟩
  rw [wins_spec,decide_eq_true_eq,top,Prod.Lex.le_iff']
  unfold score
  rw [word_value x hx,word_value y hy]
  cases (ofLex x).2 <;> cases (ofLex y).2 <;> simp [bit] <;> omega

/-- Both tie rules are fixed by wire positions. Accept equality when
the challenger y has priority. Otherwise negate the reverse test. -/
def outranks (x y : Bus (d+1)) (tie : Prop) [Decidable tie] : Output Bool :=
  let c := if tie then wins d y x else wins d x y
  ⟨Bool.xor c.value (decide (¬ tie)),c.gates+1⟩

theorem outranks_gates (x y : Bus (d+1)) (tie : Prop) [Decidable tie] :
    (outranks x y tie).gates = 6*(d+1)+1 := by
  by_cases h : tie <;> simp [outranks,h,wins_gates]

theorem outranks_iff (x y : Weight) (hx : (ofLex x).1 < 2^d)
    (hy : (ofLex y).1 < 2^d) (tie : Prop) [Decidable tie] :
    (outranks (word d x) (word d y) tie).value = true ↔ x < y ∨ (x = y ∧ tie) := by
  have pass (a : Bool) : Bool.xor a false = true ↔ a = true := by cases a <;> decide
  have flip (a : Bool) : Bool.xor a true = true ↔ ¬ a = true := by cases a <;> decide
  by_cases h : tie
  · simp only [outranks,if_pos h,decide_eq_false (not_not.mpr h),pass,word_le x y hx hy]
    exact le_iff_lt_or_eq.trans (or_congr Iff.rfl (and_iff_left h).symm)
  · simp only [outranks,if_neg h,decide_eq_true h,flip,word_le y x hy hx,not_le]
    simp only [h,and_false,or_false]

def precedes (z : Fin m → Bus (d+1)) (i j : Fin m) : Output Bool :=
  outranks (z i) (z j) (j < i)

theorem precedes_gates (z : Fin m → Bus (d+1)) (i j : Fin m) :
    (precedes z i j).gates = 6*(d+1)+1 :=
  outranks_gates (z i) (z j) (j < i)

theorem precedes_spec (w : Fin m → Weight) (h : ∀ i, (ofLex (w i)).1 < 2^d)
    (i j : Fin m) :
    (precedes (fun e => word d (w e)) i j).value = true ↔ scanKey w i < scanKey w j := by
  rw [priority_lt]
  exact outranks_iff (w i) (w j) (h i) (h j) (j < i)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.word_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.word_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.outranks_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.outranks_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.precedes_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.precedes_spec
