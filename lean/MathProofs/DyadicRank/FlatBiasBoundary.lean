import MathProofs.DyadicRank.FlatBiasStep

/-! Specify the longest prefix without running the bounded editor.
The next operation, when present, takes the extending run past B. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Online (State)
variable {B : ℕ} {v : State} {front rest : List Op}

def spills (B : ℕ) (v : State) (front : List Op) : List Op → Prop
  | [] => True
  | op::_ => B < (drive v (front ++ [op])).1.data.size

theorem size_split (hb : v.data.size ≤ B) (ops : List Op) :
    ∃ xs ys, ops = xs ++ ys ∧ (drive v xs).1.data.size ≤ B ∧ spills B v xs ys := by
  induction ops generalizing v with
  | nil => exact ⟨[],[],rfl,hb,trivial⟩
  | cons op os ih =>
    by_cases hs : (edit v op).1.2.data.size ≤ B
    · obtain ⟨xs,ys,he,hf,hg⟩ := ih hs
      refine ⟨op::xs,ys,congrArg (List.cons op) he,hf,?_⟩
      cases ys <;> exact hg
    · exact ⟨[],op::os,rfl,hb,Nat.lt_of_not_ge hs⟩

theorem spills_iff (ho : positive (front ++ rest)) :
    spills B (beginAt #[]) front rest ↔ Beyond B front rest := by
  obtain ⟨hf,hr⟩ := positive_parts ho
  cases rest with
  | nil => exact Iff.rfl
  | cons op os =>
    have hx := (Online.split_step (t := start) hr).1
    rw [spills,Beyond,(from_zero (positive_join hf hx)).1]

theorem capacity_split {ops : List Op} (ho : positive ops) (B : ℕ) :
    ∃ xs ys, ops = xs ++ ys ∧ footprint xs ≤ B ∧ Beyond B xs ys := by
  obtain ⟨xs,ys,he,hf,hg⟩ := size_split (v := beginAt #[]) (Nat.zero_le B) ops
  subst ops
  rw [(from_zero (positive_parts ho).1).1] at hf
  exact ⟨xs,ys,rfl,hf,(spills_iff ho).mp hg⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
