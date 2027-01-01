import HasseProbeBits

/-! Decode an absolute clock without searching the probes or slices.
At a floor-rounded boundary the clock belongs to the following slice. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Probes
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def candidate (i : ℕ) := (i-lo 0)/(width*width)
def sliceNumber (p i : ℕ) := ((i-lo p+1)*parts p-1)/(hi p-lo p)

def directLane (p i : ℕ) : Lane :=
  let j := sliceNumber p i
  let k := i-boundary p j
  (j,k/8192,k%8192/256,k%256)

def direct (i : ℕ) : Option (ℕ × Lane) :=
  let p := candidate i
  if p < 196 ∧ lo p ≤ i ∧ i < hi p then some (p,directLane p i) else none

variable {p i j : ℕ}

theorem candidate_eq (lt : p < 196) (hit : lo p ≤ i ∧ i < hi p) : candidate i = p := by
  have upper := hit.2.trans (address p lt).2.2.2.2.2.1
  have lower := hit.1
  have pos : 0 < width*width := by decide
  unfold candidate
  unfold lo at upper lower ⊢
  rw [Nat.zero_mul]
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_eq_add_one p]
    omega
  · rw [Nat.le_div_iff_mul_le pos]
    omega

theorem sliceNumber_eq (lt : p < 196) (left : boundary p j ≤ i)
    (right : i < boundary p (j+1)) : sliceNumber p i = j := by
  have pos := Nat.sub_pos_of_lt (address p lt).2.2.2.2.1
  have count : 0 < parts p := by unfold parts; split <;> decide
  unfold boundary at left right
  have low : (hi p-lo p)*j/parts p < i-lo p+1 := by omega
  have high : i-lo p+1 ≤ (hi p-lo p)*(j+1)/parts p := by
    have base : lo p ≤ i := (Nat.le_add_right _ _).trans left
    rw [← Nat.add_sub_of_le base] at right
    exact Nat.succ_le_of_lt (Nat.lt_of_add_lt_add_left right)
  rw [Nat.div_lt_iff_lt_mul count,Nat.mul_comm (hi p-lo p) j] at low
  rw [Nat.le_div_iff_mul_le count,Nat.mul_comm (hi p-lo p) (j+1)] at high
  unfold sliceNumber
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_eq_add_one j]
    omega
  · rw [Nat.le_div_iff_mul_le pos]
    omega

theorem direct_hit (lt : p < 196) (hit : lo p ≤ i ∧ i < hi p) :
    locate p i = some (directLane p i) := by
  cases found : locate p i with
  | none => exact ((locate_none p i lt).mp found hit).elim
  | some x =>
    obtain ⟨j,page,vec,bit⟩ := x
    have read := (locate_some p i lt _).mp found
    have left : boundary p j ≤ i := by rw [read.2.2.2.1]; exact Nat.le_add_right _ _
    have idx := sliceNumber_eq lt left read.2.2.2.2
    rw [Option.some.injEq,directLane,idx]
    dsimp only [Reads,DivisionGaps.offset] at read
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> omega

/-- Out-of-range clocks and unused bits cannot have an address.
An address determines both the probe and the exact reuse of a page. -/
theorem direct_spec (i p : ℕ) (x : Lane) :
    direct i = some (p,x) ↔ p < 196 ∧ Reads p i x := by
  constructor
  · simp only [direct]
    split
    · rename_i ok
      intro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨ok.1,(locate_some _ _ ok.1 _).mp (direct_hit ok.1 ok.2)⟩
    · intro h
      contradiction
  · rintro ⟨lt,read⟩
    have found := (locate_some p i lt x).mpr read
    have hit : lo p ≤ i ∧ i < hi p := by
      by_contra miss
      have bad := (locate_none p i lt).mpr miss
      rw [found] at bad
      contradiction
    have eq := Option.some.inj ((direct_hit lt hit).symm.trans found)
    simp only [direct,candidate_eq lt hit,ite_eq_left (And.intro lt hit),eq]

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Probes
