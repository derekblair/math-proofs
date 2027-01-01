import URMCodeAdmission

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open KeyBits
variable {b n k m j : ℕ}

/-- One mask count per group. One advance and test per raw code. -/
def testLimit (b : ℕ) :=
  let p := 7*b+1
  let d := depth b
  let side := sideCost p d d
  b*5 + paddedCost p d + side + side + 3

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
    paddedCost p (depth b) ≤ paddedCost (7*b+1) (depth b) := by
  unfold paddedCost
  gcongr

theorem side_le (hn : n ≤ 3*b) (hm : m ≤ 3*b) :
    sideCost (b+m) (fieldWidth b n m) (depth b) ≤
      sideCost (7*b+1) (depth b) (depth b) := by
  have cap : b+m ≤ 7*b+1 := by omega
  rw [field_eq hn hm]
  unfold sideCost
  gcongr

theorem insert_bound (s : Row b n m) (hn : n ≤ 3*b) (hm : m ≤ 3*b) :
    insertCharge s ≤ introVisits s * codeLimit b := by
  have hp : b+(m+1) ≤ 7*b+1 := by omega
  have width : slotDepth b b (m+1) = depth b := by
    rw [slotDepth,scale_eq (by omega : b ≤ 7*b+1) (by omega : m+1 ≤ 6*b+1)]
  rw [insertCharge,width,introVisits]
  refine sweep_bound hp ?_ (Nat.le_succ _) ?_
  · omega
  have left := density_le hp
  have right := side_le hn hm
  simp only [insertPrice,width,testLimit]
  omega

theorem join_pos (s : Row b n m) (t : Row b k j) : 1 ≤ joinVisits s t := by
  unfold joinVisits
  rw [← Finset.card_univ]
  exact Finset.card_pos.mpr ⟨fun _ => 0,Finset.mem_univ _⟩

theorem join_bound (s : Row b n m) (t : Row b k j)
    (hn : n ≤ 3*b) (hm : m ≤ 3*b) (hk : k ≤ 3*b) (hj : j ≤ 3*b) :
    joinCharge s t ≤ joinVisits s t * codeLimit b := by
  have hp : b+(m+j) ≤ 7*b+1 := by omega
  have width : slotDepth b b (m+j) = depth b := by
    rw [slotDepth,scale_eq (by omega : b ≤ 7*b+1) (by omega : m+j ≤ 6*b+1)]
  have pos := join_pos s t
  rw [joinCharge,width]
  apply sweep_bound hp pos le_rfl
  have ranks := density_le hp
  have left := side_le hn hm
  have right := side_le hk hj
  simp only [joinPrice,width,testLimit]
  omega

/-- Both streams include a marker on every record and an end marker,
even when the second stream has no payload. Each is written and read. -/
def streamLimit (b : ℕ) := 4*((7*b+1)*depth b+2)

theorem stream_bound {h count kept visits : ℕ} (size : h ≤ 7*b+1)
    (pos : 1 ≤ visits) (vis : count ≤ visits) (small : kept ≤ count) :
    streamTraffic h (depth b) count kept ≤ visits * streamLimit b := by
  have one (n : ℕ) (hn : n ≤ visits) :
      streamSize h (depth b) n ≤ visits * ((7*b+1)*depth b+2) := by
    change n*(h*depth b+1)+1 ≤ visits * (((7*b+1)*depth b+1)+1)
    rw [Nat.mul_succ visits ((7*b+1)*depth b+1)]
    exact Nat.add_le_add (Nat.mul_le_mul hn
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ size) 1)) pos
  have left := one count vis
  have right := one kept (small.trans vis)
  rw [streamTraffic,streamLimit,mul_left_comm visits 4]
  omega

/-- A row contains the two bag masks, ordered endpoint pairs,
selection flags and ranks for all bag and occurrence positions. -/
def rowLimit (b : ℕ) := 5*b + 10*b*depth b

theorem row_width (hn : n ≤ 3*b) (hm : m ≤ 3*b) :
    rowWidth b n m = 2*b+m+(b+3*m)*depth b := by
  simp only [rowWidth,Routing.spanBits_eq,field_eq hn hm]
  ring

theorem row_bound (hn : n ≤ 3*b) (hm : m ≤ 3*b) :
    rowWidth b n m ≤ rowLimit b := by
  rw [row_width hn hm,rowLimit]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega))

/-- There are at most two phase transfers per proposal in each
direction, counting the initial state and the last carry. -/
def bankLimit (b : ℕ) := 4*bankWidth (7*b+1) (depth b)

theorem bank_bound {h count visits : ℕ} (size : h ≤ 7*b+1)
    (pos : 1 ≤ visits) (vis : count ≤ visits) :
    bankTraffic h (depth b) count ≤ visits * bankLimit b := by
  have width : bankWidth h (depth b) ≤ bankWidth (7*b+1) (depth b) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ size) _
  have phases : count+1 ≤ visits*2 := by omega
  unfold bankTraffic bankLimit
  exact (Nat.mul_le_mul phases (Nat.mul_le_mul_left 2 width)).trans (le_of_eq (by ring))

/-- Stage at most two children, then pay separately for counter
storage, raw records and the stack of admitted records. -/
def trafficLimit (b : ℕ) := 4*rowLimit b + (bankLimit b + streamLimit b)

theorem transfer_bound {w visits bank bits : ℕ} (pos : 1 ≤ visits)
    (rows : w ≤ 2*rowLimit b) (phases : bank ≤ visits * bankLimit b)
    (streams : bits ≤ visits * streamLimit b) :
    (w+w) + (bank+bits) ≤ visits * trafficLimit b := by
  rw [trafficLimit,Nat.mul_add visits,Nat.mul_add visits (bankLimit b)]
  refine Nat.add_le_add ?_ (Nat.add_le_add phases streams)
  have le : 4*rowLimit b ≤ visits * (4*rowLimit b) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (4*rowLimit b) pos
  exact (show w+w ≤ 4*rowLimit b by omega).trans le

theorem insert_traffic (s : Row b n m) (hn : n ≤ 3*b) (hm : m ≤ 3*b) :
    insertTraffic s ≤ introVisits s * trafficLimit b := by
  have width : slotDepth b b (m+1) = depth b := by
    rw [slotDepth,scale_eq (by omega : b ≤ 7*b+1) (by omega : m+1 ≤ 6*b+1)]
  rw [insertTraffic,width,introVisits]
  have row := row_bound hn hm
  refine transfer_bound (Nat.succ_pos _) (by omega) ?_ ?_
  · exact bank_bound (by omega : b+(m+1) ≤ 7*b+1) (Nat.succ_pos _) (Nat.le_succ _)
  exact stream_bound (by omega : b+(m+1) ≤ 7*b+1) (Nat.succ_pos _) (Nat.le_succ _)
    (Finset.card_le_univ (Introduce.cells s))

theorem join_traffic (s : Row b n m) (t : Row b k j)
    (hn : n ≤ 3*b) (hm : m ≤ 3*b) (hk : k ≤ 3*b) (hj : j ≤ 3*b) :
    joinTraffic s t ≤ joinVisits s t * trafficLimit b := by
  have width : slotDepth b b (m+j) = depth b := by
    rw [slotDepth,scale_eq (by omega : b ≤ 7*b+1) (by omega : m+j ≤ 6*b+1)]
  have pos := join_pos s t
  rw [joinTraffic,width,jointWidth]
  have left := row_bound hn hm
  have right := row_bound hk hj
  refine transfer_bound pos (by omega) ?_ ?_
  · exact bank_bound (by omega : b+(m+j) ≤ 7*b+1) pos le_rfl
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
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.row_width
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.row_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.bank_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.transfer_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insert_traffic
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.join_traffic
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.control_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insert_control
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.join_control
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.join_pos
