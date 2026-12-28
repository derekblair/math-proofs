import HasseDivisionGap

/-! A bit address denotes the pair of source bits at one instruction.
The page number distinguishes separate reads of the same backing
storage. The final vector of a slice can have fewer than 256 live bits. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
open HasseVertexCoverFPT
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev Lane := ℕ × ℕ × ℕ × ℕ

def offset (p : Lane) := p.2.1*8192 + p.2.2.1*256 + p.2.2.2

def ReadsPair (k i : ℕ) (p : Lane) : Prop :=
  p.1 < 32 ∧ p.2.2.1 < 32 ∧ p.2.2.2 < 256 ∧
    i = cut k p.1 + offset p ∧ i < cut k (p.1+1)

private theorem span {k i : ℕ} {p : Lane} (hit : ReadsPair k i p) :
    cut k p.1 ≤ i ∧ i < cut k (p.1+1) :=
  ⟨by rw [hit.2.2.2.1]; exact Nat.le_add_right _ _,hit.2.2.2.2⟩

theorem pair_iff (k i : ℕ) (h : k < 49) :
    (∃! p, ReadsPair k i p) ↔ left k ≤ i ∧ i < right k := by
  obtain ⟨a,b⟩ := endpoints k h
  constructor
  · rintro ⟨p,hit,_⟩
    obtain ⟨lo,hi⟩ := span hit
    rw [← a,← b]
    exact ⟨(increasing k (Nat.zero_le _)).trans lo,
      hi.trans_le (increasing k (Nat.succ_le_of_lt hit.1))⟩
  · rintro ⟨lo,hi⟩
    have mem := (Tandem.adjacent_iff (increasing k) 32 i).mpr
      ⟨a.le.trans lo,hi.trans_le b.ge⟩
    obtain ⟨r,hr,low,high⟩ := mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    change cut k s ≤ i at low
    change i < cut k (s+1) at high
    let j := i-cut k s
    refine ⟨(s,j/8192,j%8192/256,j%256),?_,?_⟩
    · refine ⟨List.mem_range.mp hs,?_,?_,?_,high⟩ <;> dsimp only [offset,j] <;> omega
    · rintro ⟨t,page,vec,bit⟩ hit
      have same : t = s := Tandem.adjacent_unique (increasing k) (span hit) ⟨low,high⟩
      subst t
      dsimp only [ReadsPair,offset] at hit
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only [j] <;> omega

/-- Acceptance on the live file associates each pair with one
compiled instruction. Neither reading a bit twice nor vector padding
can increase the number of positions in the interval. -/
theorem pair_compiled {I : Input} {keep : ℕ → Bool} (p : Recorder I keep)
    (k : ℕ) (h : k < 49) (ok : accepts p k = true) (depth i : ℕ)
    (lo : left k ≤ i) (hi : i < right k) :
    (∃! lane, ReadsPair k i lane) ∧
      ∃ x, inspectAt I depth i = some x ∧ CompiledAt I i x ∧ x.code = 793 := by
  obtain ⟨x,hit,step,word,_⟩ := live p k h ok depth (i-left k) (by omega)
  rw [Nat.add_sub_of_le lo] at hit step
  exact ⟨(pair_iff k i h).mpr ⟨lo,hi⟩,x,hit,step,word⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
