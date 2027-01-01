import URMForestTrialCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
variable {b n m : ℕ} (s : Row b n m) (x : Fin b)

/-- A new pin may add one class. The target row still has b+m
positions, including the replacement for the old inactive slot. -/
def insertDepth (b m : ℕ) := slotDepth b b (m+1)

theorem value_fit (c : ↥(Introduce.cells s)) (i : Token b m) :
    Introduce.value s x c i < 2^insertDepth b m := by
  have room : Fintype.card (Introduce.Domain s) ≤ b+(m+1) := by
    rw [Introduce.Domain,Pins,Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
    exact Nat.add_le_add_right (pins_bound s.1) _
  have top : b+(m+1) < 2^insertDepth b m := fits_word b b (m+1)
  have fit (j : Introduce.Domain s) : (c.val j).val < 2^insertDepth b m :=
    ((Nat.le_of_lt_succ (c.val j).isLt).trans room).trans_lt top
  cases i with
  | inl i =>
    rw [Introduce.value]
    split
    · exact fit (.inr none)
    · split
      next h => exact fit (.inl ⟨i,h⟩)
      next => exact (Nat.zero_le _).trans_lt top
  | inr e => exact fit (.inr (some e))

def insertTrial (c : ↥(Introduce.cells s)) : Output (Row b n m) :=
  let z := rankArray (fun _ : Token b m => true)
    (fun j => digits (insertDepth b m) (Introduce.value s x c j))
  ⟨(fun i => decide (i = x) || s.1 i,s.2.1,s.2.2.1,s.2.2.2.1,
    fun i => readIndex (Fintype.card (Token b m)) (z.value i)),z.gates⟩

theorem insertTrial_eq (c : ↥(Introduce.cells s)) :
    insertTrial s x c = ⟨Introduce.activate s x c,rankPrice b m (insertDepth b m)⟩ := by
  have room : b+m < 2^(insertDepth b m+1) := by
    have top : b+(m+1) < 2^insertDepth b m := fits_word b b (m+1)
    rw [pow_succ]
    omega
  let a := fun _ : Token b m => true
  have all (j : Token b m) : a j = true ↔ ∃ i, (id : Token b m → Token b m) i = j :=
    iff_of_true rfl ⟨j,rfl⟩
  have eq (i : Token b m) : readIndex (Fintype.card (Token b m))
      ((rankArray a (fun j => digits (insertDepth b m) (Introduce.value s x c j))).value i) =
      indexRank (Introduce.value s x c) i := by
    exact readIndex_spec a (Introduce.value s x c) id (fun _ _ h => h) all
      (value_fit s x c) room i
  simp only [a] at eq
  simp only [insertTrial,eq,rankArray_gates,Introduce.activate] <;> rfl

theorem insertCost_le (hm : m ≤ 3*b) : rankPrice b m (insertDepth b m) ≤ trialLimit b := by
  have hv : b ≤ 7*b+1 := by omega
  have cap : m+1 ≤ 6*b+1 := by omega
  have hm' : m ≤ 6*b+1 := by omega
  rw [insertDepth,slotDepth,scale_eq hv cap]
  have ranks : rankPrice b m (depth b) ≤ rankPrice (7*b+1) (6*b+1) (depth b) := by
    unfold rankPrice
    gcongr
  unfold trialLimit slotLimit
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.value_fit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.insertTrial_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.insertCost_le
