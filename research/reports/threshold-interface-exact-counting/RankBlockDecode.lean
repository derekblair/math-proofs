import Std

def adjacentThreshold (s a : Nat) : Bool :=
  decide (a ≤ s) && !(decide (a+1 ≤ s))

theorem adjacentThreshold_exact (s a : Nat) :
    adjacentThreshold s a = true ↔ s = a := by
  unfold adjacentThreshold
  simp
  omega

def decodeThresholdBit (B s j : Nat) : Bool :=
  (List.range B).any (fun a => adjacentThreshold s a && a.testBit j)

theorem decodeThresholdBit_iff (B s j : Nat) (hs : s < B) :
    decodeThresholdBit B s j = true ↔ s.testBit j = true := by
  simp only [decodeThresholdBit, List.any_eq_true, Bool.and_eq_true, List.mem_range, adjacentThreshold_exact]
  constructor
  · rintro ⟨a,ha,he,hb⟩
    simpa [← he] using hb
  · intro h
    exact ⟨s,hs,rfl,h⟩

theorem decodeThresholdBit_exact (B s j : Nat) (hs : s < B) :
    decodeThresholdBit B s j = s.testBit j := by
  have h := decodeThresholdBit_iff B s j hs
  cases a : decodeThresholdBit B s j <;> cases b : s.testBit j <;> simp [a,b] at h ⊢

#print axioms decodeThresholdBit_exact

theorem bitvec_threshold_decode (x : BitVec b) (j : Nat) :
    decodeThresholdBit (2^b) x.toNat j = x.getLsbD j := by
  rw [decodeThresholdBit_exact _ _ _ x.isLt]
  rfl

#print axioms bitvec_threshold_decode
