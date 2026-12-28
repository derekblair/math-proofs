import HasseDoubleWords

/-! Match the local address in each requested slice to a word of the
compiled execution. Each successful pop has a unique page, vector and
bit. The empty read belongs to the clock but has no data bit. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Doubling
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def slice (u k i : ℕ) := 50*(2^u-1) + k*(10*2^u) + i
def offset (u i : ℕ) := (height u+1)*i/(10*2^u)

def AtBit (n j : ℕ) (p : ℕ × ℕ × ℕ) : Prop :=
  p.2.1 < 64 ∧ p.2.2 < 256 ∧ j = p.1*16384 + p.2.1*256 + p.2.2 ∧ j < n

theorem bit_iff (n j : ℕ) : (∃! p, AtBit n j p) ↔ j < n := by
  constructor
  · rintro ⟨_,h,_⟩
    exact h.2.2.2
  · intro live
    refine ⟨(j/16384,j%16384/256,j%256),?_,?_⟩
    · dsimp only [AtBit]
      omega
    · rintro ⟨page,vec,bit⟩ h
      dsimp only [AtBit] at h
      apply Prod.ext
      · dsimp only
        omega
      · apply Prod.ext <;> dsimp only <;> omega

private theorem bounds {u k i : ℕ} (level : u < 3) (loop : k < 5) (part : i < 10*2^u) :
    cut (slice u k i) = start u + k*(height u+1) + offset u i ∧
      cut (slice u k i+1) ≤ start u + k*(height u+1) + (height u+1) ∧
      slice u k i+1 ≤ 350 := by
  have endCut := request u k (10*2^u) level loop le_rfl
  rw [Nat.mul_div_cancel _ (by positivity)] at endCut
  have le : slice u k i+1 ≤ slice u k (10*2^u) := by unfold slice; omega
  refine ⟨request u k i level loop part.le,(increasing.monotone le).trans_eq endCut,le.trans ?_⟩
  interval_cases u <;> norm_num [slice] <;> omega

/-- The number of data bits excludes the failed read when present. -/
def pops (u k i : ℕ) :=
  min (cut (slice u k i+1) - cut (slice u k i)) (height u - offset u i)

theorem slice_word (u k i j : ℕ) (level : u < 3) (loop : k < 5) (part : i < 10*2^u)
    (inside : j < cut (slice u k i+1) - cut (slice u k i)) :
    let pos := cut (slice u k i) + j
    ((∃! p, AtBit (pops u k i) j p) ∧
      (allCodes (Points.antichain 0))[pos]? = some (liveWord k)) ∨
    ((¬ ∃ p, AtBit (pops u k i) j p) ∧ offset u i+j = height u ∧
      (allCodes (Points.antichain 0))[pos]? = some 5) := by
  obtain ⟨base,limit,bound⟩ := bounds level loop part
  have lo := endpoints.2.2.2.1.trans (increasing.monotone (Nat.zero_le (slice u k i)))
  have hi := (increasing.monotone bound).trans endpoints.2.2.2.2.1
  have pos : cut (slice u k i)+j < cut (slice u k i+1) := by omega
  have fits : offset u i+j ≤ height u := by omega
  have code := predicted (cut (slice u k i)+j) (by omega) (pos.trans_le hi)
  rw [base,Nat.add_assoc (start u + k*(height u+1)),loop_word u k _ level loop fits] at code
  dsimp only
  rw [base,Nat.add_assoc (start u + k*(height u+1))]
  by_cases live : offset u i+j < height u
  · rw [ite_eq_left live] at code
    exact Or.inl ⟨(bit_iff _ _).mpr (by unfold pops; omega),code⟩
  · rw [ite_eq_right live] at code
    refine Or.inr ⟨?_,by omega,code⟩
    rintro ⟨p,h⟩
    have bit := h.2.2.2
    unfold pops at bit
    omega

end HasseCounting.Stack.SampleSweep.Segment.Witness.Doubling
