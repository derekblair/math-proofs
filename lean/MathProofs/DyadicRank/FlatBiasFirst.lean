import MathProofs.DyadicRank.FlatBiasWidth

/-! Admission of the first word at an arbitrary cap. A failed
first put pays for one guard and makes no tape contacts. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word)
open Cache.Slots.Deferred (cursorWidth)
variable {A B w : ℕ} {ops : List Op}

theorem first_size (x : Word w) : footprint [.put w x] = cursorWidth w+w := by
  have hg := (initial 0 0).gap.trans (Nat.eq_zero_of_le_zero (gap_spec (boot 0 0).1).1)
  have hu : start.used = 0 := rfl
  simp only [footprint,need,hg,hu,Nat.max_zero,stop,base,Nat.zero_add,Nat.one_mul]

theorem limited_refused (ha : B < 2^A) (x : Word w) (ops : List Op)
    (hs : B < cursorWidth w+w) :
    limited A B (.put w x :: ops) = ((false,blank),reserveFee A 0 1 w) := by
  have he := reserve_eq A (bias A B) 1 w
  have ht := bias_eq ha
  rw [Nat.one_mul,ite_eq_right (show ¬ bias A B + cursorWidth w + w < 2^A by omega)] at he
  have hm : max 0 (0+1) = 1 := by decide
  have hc : max 0 (0+w) = w := by rw [Nat.zero_add,max_eq_right (Nat.zero_le _)]
  rw [limited,biasedRun]
  dsimp only [biasedStep,blank,vacancy,total]
  rw [hm,hc,he]
  simp [reserveFee]

theorem admitted_split (hw : 0 < w) (x : Word w) (hs : cursorWidth w+w ≤ B)
    (ho : positive ops) :
    ∃ xs ys, ops = xs ++ ys ∧ footprint (.put w x :: xs) ≤ B ∧
      Beyond B (.put w x :: xs) ys := by
  have hh : positive (.put w x :: ops) := ⟨hw,ho⟩
  obtain ⟨front,rest,he,hf,hg⟩ := capacity_split hh B
  cases front with
  | nil =>
    rw [List.nil_append] at he
    subst rest
    change B < footprint [.put w x] at hg
    rw [first_size] at hg
    exact (Nat.not_lt_of_ge hs hg).elim
  | cons op xs =>
    rw [List.cons_append] at he
    obtain ⟨rfl,ht⟩ := List.cons.inj he
    exact ⟨xs,rest,ht,hf,hg⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
