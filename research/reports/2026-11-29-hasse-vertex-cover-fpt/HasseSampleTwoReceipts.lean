import HasseProbeReceipt

/-! Compute sample 2 directly from the width, the dispatch polynomial
and the probe clocks. These calculations give the predicted log fields.
They do not certify the run from the machine header to the dispatch. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Transfer
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def atProbe (w entry p : ℕ) : Scan :=
  let a := w*w/3 + w/5 + p*(w*w) + 1
  let i := (a-entry)/(4*w+5)
  let off := (a-entry)%(4*w+5)-1
  let pass := off/(w+1)
  let b := entry+i*(4*w+5)+(pass+1)*(w+1)-4096
  ⟨w,i,pass,off%(w+1),a,b-a,if p%4 = 0 then 32 else 56⟩

def sampleTwo (p : ℕ) :=
  let w := 8*66283^3
  let entry := 2233290473914583023 + 2*(4*w*w+69*w+77) + (18*w+27)*97
  atProbe w entry p

theorem sample_valid {p : ℕ} (lo : 9 ≤ p) (hi : p ≤ 11) :
    (sampleTwo p).Valid ∧ (sampleTwo p).parts = 56 := by
  have cases : p = 9 ∨ p = 10 ∨ p = 11 := by omega
  rcases cases with rfl | rfl | rfl <;> decide +kernel

def Scan.tally (s : Scan) (f : ℕ → ℕ) :=
  ((List.range s.parts).map fun j => f (s.clock (j+1)-s.clock j)).sum

theorem Scan.total (s : Scan) (ok : s.Valid) : s.tally id = s.size := by
  have aux (n : ℕ) :
      ((List.range n).map fun j => id (s.clock (j+1)-s.clock j)).sum + s.start = s.clock n := by
    induction n with
    | zero => simp [(s.ends ok).1]
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
      have step := s.increasing ok n
      dsimp only [id] at ih ⊢
      omega
  exact Nat.add_right_cancel ((aux s.parts).trans ((s.ends ok).2.trans (Nat.add_comm _ _)))

theorem comparison :
    (sampleTwo 11).phase = 0 ∧
    (sampleTwo 11).clock 0 = 61510686732164322486735786719681 ∧
    (sampleTwo 11).clock 56 = 61510686732164324641721462585904 ∧
    (sampleTwo 11).tally (· / 8192) = 263059774880 ∧
    (sampleTwo 11).tally (fun n => n%8192/256) = 168 ∧
    (sampleTwo 11).tally (· % 256) = 6255 ∧
    (sampleTwo 11).size = 2154985675866223 ∧
    (sampleTwo 9).size + (sampleTwo 10).size + (sampleTwo 11).size = 4717696281875550 := by
  decide +kernel

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Transfer
