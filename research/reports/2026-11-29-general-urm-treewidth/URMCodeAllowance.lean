import URMCodeAdmission

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open KeyBits
variable {b n k m j : ℕ}

/-- One mask count per group. One advance and test per raw code. -/
def testLimit (b : ℕ) :=
  let p := 7*b+1
  let d := depth b
  let side := restrictionCost p d d
  b*5 + densityCost p d + side + side + 3

def codeLimit (b : ℕ) :=
  let h := 7*b+1
  let d := depth b
  h*(5*d) + h*(10*d+6) + testLimit b

theorem sweep_bound {h count visits price : ℕ} (size : h ≤ 7*b+1)
    (pos : 1 ≤ visits) (vis : count ≤ visits) (cost : price ≤ testLimit b) :
    clockCost h (depth b) count + count * price ≤ visits * codeLimit b := by
  simp only [codeLimit,clockCost,Nat.mul_add visits]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (Nat.mul_le_mul vis cost)
  · exact (Nat.mul_le_mul_right (5*depth b) size).trans
      (by simpa only [one_mul] using Nat.mul_le_mul_right ((7*b+1)*(5*depth b)) pos)
  · exact Nat.mul_le_mul vis (Nat.mul_le_mul_right _ size)

theorem field_eq (hn : n ≤ 3*b) (hm : m ≤ 3*b) : fieldWidth b n m = depth b := by
  rw [fieldWidth,max_eq_left (by omega : b+n+m+1 ≤ 7*b+1),depth]

theorem density_le {p : ℕ} (hp : p ≤ 7*b+1) :
    densityCost p (depth b) ≤ densityCost (7*b+1) (depth b) := by
  unfold densityCost
  gcongr

theorem side_le (a : Fin b → Bool) (hn : n ≤ 3*b) (hm : m ≤ 3*b) :
    restrictionCost (Fintype.card (Pins a (Fin m))) (fieldWidth b n m) (depth b) ≤
      restrictionCost (7*b+1) (depth b) (depth b) := by
  have cap : Fintype.card (Pins a (Fin m)) ≤ 7*b+1 := by
    rw [Pins,Fintype.card_sum,Fintype.card_fin]
    have := pins_bound a
    omega
  rw [field_eq hn hm]
  unfold restrictionCost
  gcongr

theorem insert_bound (s : Row b n m) (hn : n ≤ 3*b) (hm : m ≤ 3*b) :
    insertCharge s ≤ introVisits s * codeLimit b := by
  have hp : Fintype.card (Introduce.Domain s) ≤ 7*b+1 := by
    rw [Introduce.Domain,Pins,Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
    have := pins_bound s.1
    omega
  have width : slotDepth b b (m+1) = depth b := by
    rw [slotDepth,scale_eq (by omega : b ≤ 7*b+1) (by omega : m+1 ≤ 6*b+1)]
  rw [insertCharge,width,introVisits]
  refine sweep_bound (by omega : b+(m+1) ≤ 7*b+1) ?_ (Nat.le_succ _) ?_
  · omega
  have left := density_le hp
  have right := side_le s.1 hn hm
  simp only [insertPrice,width,testLimit]
  omega

theorem join_pos (s : Row b n m) (t : Row b k j) : 1 ≤ joinVisits s t := by
  unfold joinVisits
  rw [← Finset.card_univ]
  exact Finset.card_pos.mpr ⟨fun _ => 0,Finset.mem_univ _⟩

theorem join_bound (s : Row b n m) (t : Row b k j)
    (hn : n ≤ 3*b) (hm : m ≤ 3*b) (hk : k ≤ 3*b) (hj : j ≤ 3*b) :
    joinCharge s t ≤ joinVisits s t * codeLimit b := by
  have hp : Fintype.card (Joint s.1 m j) ≤ 7*b+1 := by
    rw [Joint,Pins,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    have := pins_bound s.1
    omega
  have width : slotDepth b b (m+j) = depth b := by
    rw [slotDepth,scale_eq (by omega : b ≤ 7*b+1) (by omega : m+j ≤ 6*b+1)]
  have pos := join_pos s t
  rw [joinCharge,width]
  apply sweep_bound (by omega : b+(m+j) ≤ 7*b+1) pos le_rfl
  have ranks := density_le hp
  have left := side_le s.1 hn hm
  have right := side_le s.1 hk hj
  simp only [joinPrice,width,testLimit]
  omega

/-- Both streams include a marker on every record and an end marker,
even when the second stream has no payload. Each is written and read. -/
def trafficLimit (b : ℕ) := 4*((7*b+1)*depth b+2)

theorem stream_bound {h count kept visits : ℕ} (size : h ≤ 7*b+1)
    (pos : 1 ≤ visits) (vis : count ≤ visits) (small : kept ≤ count) :
    streamTraffic h (depth b) count kept ≤ visits * trafficLimit b := by
  have one (n : ℕ) (hn : n ≤ visits) :
      streamSize h (depth b) n ≤ visits * ((7*b+1)*depth b+2) := by
    change n*(h*depth b+1)+1 ≤ visits * (((7*b+1)*depth b+1)+1)
    rw [Nat.mul_succ visits ((7*b+1)*depth b+1)]
    exact Nat.add_le_add (Nat.mul_le_mul hn
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ size) 1)) pos
  have left := one count vis
  have right := one kept (small.trans vis)
  rw [streamTraffic,trafficLimit,mul_left_comm visits 4]
  omega

theorem insert_traffic (s : Row b n m) (hm : m ≤ 3*b) :
    insertTraffic s ≤ introVisits s * trafficLimit b := by
  have width : slotDepth b b (m+1) = depth b := by
    rw [slotDepth,scale_eq (by omega : b ≤ 7*b+1) (by omega : m+1 ≤ 6*b+1)]
  rw [insertTraffic,width,introVisits]
  exact stream_bound (by omega : b+(m+1) ≤ 7*b+1) (Nat.succ_pos _) (Nat.le_succ _)
    (Finset.card_le_univ (Introduce.cells s))

theorem join_traffic (s : Row b n m) (t : Row b k j) (hm : m ≤ 3*b) (hj : j ≤ 3*b) :
    joinTraffic s t ≤ joinVisits s t * trafficLimit b := by
  have width : slotDepth b b (m+j) = depth b := by
    rw [slotDepth,scale_eq (by omega : b ≤ 7*b+1) (by omega : m+j ≤ 6*b+1)]
  have pos := join_pos s t
  rw [joinTraffic,width]
  exact stream_bound (by omega : b+(m+j) ≤ 7*b+1) pos le_rfl
    (Finset.card_le_univ (RowJoin.orders s t))

/-- Inspect the writer flag and both markers up to and including
their stops, and the admission bit once per raw record. -/
theorem control_bound {count kept visits : ℕ}
    (pos : 1 ≤ visits) (vis : count ≤ visits) (small : kept ≤ count) :
    controlCost count kept ≤ visits * 7 := by
  unfold controlCost
  omega

theorem insert_control (s : Row b n m) :
    insertControl s ≤ introVisits s * 7 := by
  rw [insertControl,introVisits]
  exact control_bound (Nat.succ_pos _) (Nat.le_succ _) (Finset.card_le_univ (Introduce.cells s))

theorem join_control (s : Row b n m) (t : Row b k j) :
    joinControl s t ≤ joinVisits s t * 7 := by
  have pos := join_pos s t
  exact control_bound pos le_rfl (Finset.card_le_univ (RowJoin.orders s t))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.sweep_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.field_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.density_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.side_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insert_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.join_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.stream_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insert_traffic
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.join_traffic
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.control_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insert_control
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.join_control
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.join_pos
