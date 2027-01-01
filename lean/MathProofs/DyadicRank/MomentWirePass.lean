import MathProofs.DyadicRank.MomentWireCode

/-! A marked end and a head initially at the first cell. Each step
on a cell costs one symbol operation and two moves, including return.
Probe includes a final test. The two subsequent passes know their count. -/
namespace DyadicRank.MomentWire

def probe : ℕ → Cells → Bool × ℕ
  | 0, _ => (true,1)
  | _+1, [] => (false,1)
  | w+1, _ :: s =>
    let r := probe w s
    (r.1,r.2+3)

theorem probe_eq (w : ℕ) (s : Cells) :
    (probe w s).1 = decide (w ≤ s.length) ∧ (probe w s).2 = 3*min w s.length+1 := by
  induction w generalizing s with
  | zero => simp [probe]
  | succ w ih =>
    cases s with
    | nil => simp [probe]
    | cons x s =>
      obtain ⟨he,hc⟩ := ih s
      simp only [probe,he,hc,List.length_cons]
      exact ⟨decide_eq_decide.mpr (by omega),by omega⟩

def sample : ℕ → Cells → Cells × ℕ
  | 0, _ => ([],0)
  | _+1, [] => ([],1)
  | w+1, x :: s =>
    let r := sample w s
    (x :: r.1,r.2+3)

def stamp : Cells → Cells → Cells × ℕ
  | [], s => (s,0)
  | _ :: _, [] => ([],1)
  | x :: xs, _ :: s =>
    let r := stamp xs s
    (x :: r.1,r.2+3)

theorem sample_cost {w : ℕ} {s : Cells} (h : w ≤ s.length) :
    (sample w s).2 = 3*w := by
  induction w generalizing s with
  | zero => rfl
  | succ w ih =>
    cases s with
    | nil => simp at h
    | cons x s =>
      simp only [sample,ih (s := s) (Nat.le_of_succ_le_succ h),Nat.mul_succ]

theorem sample_image (xs s : Cells) :
    sample xs.length (xs ++ s) = (xs,3*xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.cons_append,sample,ih,Nat.mul_succ]

theorem stamp_eq (xs s : Cells) (h : xs.length ≤ s.length) :
    stamp xs s = (xs ++ s.drop xs.length,3*xs.length) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases s with
    | nil => simp at h
    | cons y s =>
      change (x :: (stamp xs s).1,(stamp xs s).2+3) =
        (x :: (xs ++ s.drop xs.length),3*(xs.length+1))
      rw [ih s (Nat.le_of_succ_le_succ h),Nat.mul_succ]

theorem stamp_length (xs s : Cells) (h : xs.length ≤ s.length) :
    (stamp xs s).1.length = s.length := by
  rw [stamp_eq xs s h]
  simp only [List.length_append,List.length_drop]
  omega

end DyadicRank.MomentWire
