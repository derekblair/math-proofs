import MathProofs.DyadicRank.FlatBiasExact

/-! The narrowest port admits precisely the same commands as a
wider one. Each extra bit costs one more column per attempted adder,
including the adders of a rejected put. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Cache.Slots.Deferred (cursorWidth)
variable {A B : ℕ} {ops : List Op}

def limited (A B : ℕ) (ops : List Op) := biasedRun A (bias A B) blank ops

def totalRows (xs ys : List Op) :=
  rowsUsed (beginAt #[]) xs + lastRows (afterFront xs) ys

theorem limited_width (ho : positive ops) (B d : ℕ) :
    let A := cursorWidth B
    let a := limited A B ops
    let b := limited (A+d) B ops
    ∃ xs ys, ops = xs ++ ys ∧ footprint xs ≤ B ∧ Beyond B xs ys ∧
      b.1 = a.1 ∧ b.2 = a.2 + totalRows xs ys*d := by
  obtain ⟨xs,ys,he,hf,hs⟩ := capacity_split ho B
  subst ops
  have ha : B < 2^cursorWidth B := Packed.vertex_fit B
  have hb : B < 2^(cursorWidth B+d) :=
    ha.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  refine ⟨xs,ys,rfl,hf,hs,?_⟩
  dsimp only [limited]
  rw [biased_exact ha ho hf hs,biased_exact hb ho hf hs]
  refine ⟨rfl,?_⟩
  dsimp only [exactFee,totalRows]
  ring

theorem limited_iff (ha : B < 2^A) (ho : positive ops) :
    (limited A B ops).1.1 = true ↔ footprint ops ≤ B := by
  constructor
  · obtain ⟨xs,ys,he,hf,hs⟩ := capacity_split ho B
    subst ops
    rw [limited,biased_exact ha ho hf hs]
    intro ht
    rw [(ranAll_iff ys).mp ht,List.append_nil]
    exact hf
  · intro hb
    have he := biased_exact (front := ops) (rest := []) ha (by simpa using ho) hb trivial
    rw [List.append_nil] at he
    simp only [limited,he,ranAll]

theorem exact_size (ho : positive ops) :
    let F := footprint ops
    let r := limited (cursorWidth F) F ops
    r.1.1 = true ∧ r.1.2 = (runTape ops).1 ∧ r.1.2.tape.length = F := by
  have he := biased_exact (front := ops) (rest := []) (Packed.vertex_fit (footprint ops))
    (by simpa using ho) le_rfl trivial
  rw [List.append_nil] at he
  dsimp only [limited]
  rw [he]
  exact ⟨rfl,(runTape_spec ho).1.symm,(from_zero ho).1⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
