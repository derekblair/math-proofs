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

/-- Identifiers are circuit positions. For a smaller identifier j the
non-strict comparison suffices. Otherwise negate the reverse test. -/
def precedes (z : Fin m → Bus (d+1)) (i j : Fin m) : Output Bool :=
  let c := if j < i then wins d (z j) (z i) else wins d (z i) (z j)
  ⟨Bool.xor c.value (decide (¬ j < i)),c.gates+1⟩

theorem precedes_gates (z : Fin m → Bus (d+1)) (i j : Fin m) :
    (precedes z i j).gates = 6*(d+1)+1 := by
  by_cases h : j < i <;> simp [precedes,h,wins_gates]

theorem precedes_spec (w : Fin m → Weight) (h : ∀ i, (ofLex (w i)).1 < 2^d)
    (i j : Fin m) :
    (precedes (fun e => word d (w e)) i j).value = true ↔ scanKey w i < scanKey w j := by
  have pass (x : Bool) : Bool.xor x false = true ↔ x = true := by cases x <;> decide
  have flip (x : Bool) : Bool.xor x true = true ↔ ¬ x = true := by cases x <;> decide
  rw [priority_lt]
  by_cases idlt : j < i
  · simp only [precedes,if_pos idlt,decide_eq_false (not_not.mpr idlt),pass,word_le _ _ (h i) (h j)]
    exact le_iff_lt_or_eq.trans (or_congr Iff.rfl (and_iff_left idlt).symm)
  · simp only [precedes,if_neg idlt,decide_eq_true idlt,flip,word_le _ _ (h j) (h i),not_le]
    simp only [idlt,and_false,or_false]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.word_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.word_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.precedes_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.precedes_spec
