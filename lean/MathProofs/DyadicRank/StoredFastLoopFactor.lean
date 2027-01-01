import MathProofs.DyadicRank.StoredFastLoopReplay
import MathProofs.DyadicRank.StoredFastLoopGuard
import MathProofs.DyadicRank.StoredFastLoopMergeRank

/-! Rescan the actual merge output in its returned order. The right
factor uses exactly those original rows. Every left row reuses the
same numeric transcript and starts from zero. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot
open Matrix
open StoredPivot (value)
variable {q n : ℕ} [Fact q.Prime] {N : Rows} {t : Shore} {xs ys : List ℕ}

theorem interpolate (hn : simple N ys) (ht : t.2 ≤ n)
    {w : Fin n → ZMod q} (hw : w ∈ rows (ZMod q) n N t ys) :
    let B := panel (ZMod q) n N t ys
    ∀ y, value B (replay B w (batch q N t ys).tape 0) y = w y := by
  let B := panel (ZMod q) n N t ys
  have hr : w ∈ LinearMap.range B.vecMulLinear := by
    rw [range_vecMulLinear]
    exact hw
  obtain ⟨d,hd⟩ := hr
  refine replay_spec hn ht (List.Subset.refl _) (initial _) (start_cover hn) w 0 d ?_
  intro y
  rw [Matrix.one_mul,show value B (0 : Fin ys.length → ZMod q) y = 0 by simp [value], sub_zero]
  exact (congrFun hd y).symm

def project (q n : ℕ) [Fact q.Prime] (N : Rows) (t : Shore) (xs ys : List ℕ) :=
  let tape := (batch q N t ys).tape
  let B := panel (ZMod q) n N t ys
  Matrix.of fun i : Fin xs.length => replay B (row (ZMod q) n N t (xs.get i)) tape 0

theorem factor (hd : xs.Nodup) (hn : simple N xs) (ht : t.2 ≤ n) (d : ℕ) :
    let ys := (merge N (pick q) t d xs).chosen
    let tape := (batch q N t ys).tape
    let A := panel (ZMod q) n N t xs
    let B := panel (ZMod q) n N t ys
    ys.length = A.rank ∧ tape.length = ys.length ∧
      (∀ u ∈ tape, u.norm.size = ys.length) ∧ project q n N t xs ys * B = A := by
  intro ys tape A B
  have h := (merge_rank (q := q) hd hn ht d).1
  have hy : simple N ys := fun x hx => hn x (h.subset hx)
  have hb := picked (q := q) h.distinct hy ht
  have hs := sizes q ys (columns ys.length (keys N t ys)) (identity ys.length)
  have hl : tape.length = (batch q N t ys).result.kept.length := hs.1
  rw [batch_eq h.distinct hy] at hl
  refine ⟨h.size, hl.trans (hb.size.trans ((rank_eq h.same).trans h.size.symm)), hs.2, ?_⟩
  ext x y
  have hw : row (ZMod q) n N t (xs.get x) ∈ rows (ZMod q) n N t ys := by
    rw [h.same]
    exact row_mem (List.get_mem ..)
  exact interpolate hy ht hw y

end DyadicRank.StoredBit.FastLoop.Pivot
