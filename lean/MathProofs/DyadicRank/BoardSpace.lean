import MathProofs.DyadicRank.CachedStrip

/-! Persistent payload. Each original vertex identifier fits in H
bits. A board stores one identifier per selected row, a numerator
rectangle and one determinant, including at rank zero. -/
noncomputable section
namespace DyadicRank.Cache
open Route Arena Sparse Finset
variable {n : ℕ} {N : Input n} {xs ys : List (Fin n)} {h : Heap n} {p : ℕ}

theorem grab_size (ps : List ℕ) (h : Heap n) (p : ℕ) (xs : List (Fin n)) :
    let z := grab ps h p xs
    z.ids.size = (keys z.ids).card := by
  have ht (d : ℕ) (vs : List xs.toFinset) :
      let t := choose ps (limit (Fin n)) (field h p xs) d vs
      t.ids.size = (keys t.ids).card := by
    cases d <;> simp only [choose,process,vector_size,keys_vector]
  exact ht _ _

theorem dimension (t : Index h p (panel N xs ys).1) :
    let b := board h p xs
    b.ids.size = (keys b.ids).card ∧
    (keys b.ids).card ≤ (cut (host N) xs.toFinset ys.toFinset).rank := by
  refine ⟨grab_size _ _ _ _,?_⟩
  rw [(board_eq t).1,(factor _ _).1,rows_eq]
  exact Matrix.rank_submatrix_le _ _ _

def boardBits {I : Type} [DecidableEq I] (b : Board n I) :=
  b.ids.size*height n + (b.coeffs.size+1)*(spanBits n (keys b.ids).card+1)

def perVertex (n r : ℕ) := height n + (r+1)*(spanBits n r+1)

theorem boardBits_le (t : Index h p (panel N xs ys).1) (r : ℕ)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r) :
    boardBits (board h p xs) ≤ xs.length * perVertex n r + (spanBits n r+1) := by
  let b := board h p xs
  have ha : (keys b.ids).card ≤ xs.length :=
    (card_le_univ _).trans (by rw [Fintype.card_coe]; exact List.toFinset_card_le _)
  have hb : (keys b.ids).card ≤ r := (dimension t).2.trans hr
  have hi : b.ids.size ≤ xs.length := (dimension t).1.le.trans ha
  have hc : b.coeffs.size = Fintype.card xs.toFinset * (keys b.ids).card := by
    simp only [b,board,project,save_size,Fintype.card_coe]
  have he : b.coeffs.size ≤ xs.length*r := by
    rw [hc,Fintype.card_coe]
    exact Nat.mul_le_mul (List.toFinset_card_le _) hb
  change boardBits b ≤ _
  unfold boardBits perVertex
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ hi)
    (Nat.mul_le_mul (Nat.succ_le_succ he) (Nat.succ_le_succ (span_mono n hb)))).trans ?_
  nlinarith

end DyadicRank.Cache
