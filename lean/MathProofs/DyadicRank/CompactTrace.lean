import MathProofs.DyadicRank.CompactActions

/-! Different word widths may interleave. Rejections, stale
indices and releases are all allowed in the command stream. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
open Arena (Word)
variable {m c i w : ℕ} {a : Pool m c}

inductive Op where
  | put (v : ℕ) (x : Word v)
  | drop (j : ℕ)

def step (a : Pool m c) : Op → Pool m c
  | .put _ x => (a.insert x).1.2
  | .drop j => (a.retire j).1.2

def run (a : Pool m c) (ops : List Op) := ops.foldl step a

theorem step_spec (h : a.Fits) (op : Op) :
    (step a op).Fits ∧ ∀ i v (x : Word v), a.read i v = some x → op ≠ .drop i →
      (step a op).read i v = some x := by
  cases op with
  | put u y =>
    by_cases hr : a.Room u
    · obtain ⟨_,_,hf,_,_,ha⟩ := insert_spec h hr y
      refine ⟨hf,?_⟩
      intro j v x he _
      have hn : j ≠ a.gap := by
        obtain ⟨_,hv,hl⟩ := hit he
        have hg := (gap_spec a).2.1 hr.2.1
        intro eq
        rw [eq,hg] at hl
        omega
      exact (ha j hn v).trans he
    · rw [step,insert_eq h,ite_eq_right hr]
      exact ⟨h,fun _ _ _ he _ => he⟩
  | drop k =>
    rw [step,retire_eq h]
    by_cases hk : k < m
    · rw [ite_eq_left hk]
      by_cases hz : a.len k = 0
      · rw [ite_eq_left hz]
        exact ⟨h,fun _ _ _ he _ => he⟩
      · rw [ite_eq_right hz]
        refine ⟨close_fits h hk,?_⟩
        intro j v x he hn
        have hj : j ≠ k := fun e => hn (by rw [e])
        exact ((close_spec h hk).1.read hj v).trans he
    · rw [ite_eq_right hk]
      exact ⟨h,fun _ _ _ he _ => he⟩

theorem held (h : a.Fits) {x : Word w} (he : a.read i w = some x)
    (ops : List Op) (hn : Op.drop i ∉ ops) :
    (run a ops).Fits ∧ (run a ops).read i w = some x := by
  induction ops generalizing a with
  | nil => exact ⟨h,he⟩
  | cons op ops ih =>
    obtain ⟨hf,hr⟩ := step_spec h op
    have hv := hr i w x he (fun e => hn (List.mem_cons.mpr (Or.inl e.symm)))
    exact ih hf hv (fun e => hn (List.mem_cons_of_mem _ e))

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
