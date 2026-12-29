import MathProofs.DyadicRank.MomentRediscoverBlocks

/-! Pick a source and an occupied column for each distinct
nonempty row. The resulting minor is the identity, so the blank
needs to be counted only once across the two orientations. -/
noncomputable section
namespace DyadicRank.MomentRediscover
open Finset
open MomentTwin (Undirected)
open MomentObstruction (alphabet)
open Route (Input)
variable {n r : ℕ} {N : Input n} {L T : Finset (Fin n)}

theorem Blocks.minor (h : Blocks (MomentTrace.rows N L T)) :
    ((MomentTrace.rows N L T).erase ∅).card ≤ (cut (Sparse.host N) L T).rank := by
  let F := (MomentTrace.rows N L T).erase ∅
  have hm (i : ↥F) : i.val ∈ MomentTrace.rows N L T := (mem_erase.mp i.property).2
  have hx (i : ↥F) : ∃ x ∈ L, (N x).toFinset ∩ T = i.val := mem_image.mp (hm i)
  have hy (i : ↥F) : ∃ y, y ∈ i.val := nonempty_iff_ne_empty.mpr (mem_erase.mp i.property).1
  let x (i : ↥F) := (hx i).choose
  let y (i : ↥F) := (hy i).choose
  have he (i : ↥F) : (N (x i)).toFinset ∩ T = i.val := (hx i).choose_spec.2
  have hi (i : ↥F) : y i ∈ i.val := (hy i).choose_spec
  have ht (i : ↥F) : y i ∈ T := (mem_inter.mp (show y i ∈ (N (x i)).toFinset ∩ T by
    rw [he]; exact hi i)).2
  have hit (i j : ↥F) : y j ∈ N (x i) ↔ i = j := by
    constructor
    · intro ha
      have hb : y j ∈ i.val := by
        rw [← he i]
        exact mem_inter.mpr ⟨List.mem_toFinset.mpr ha,ht j⟩
      exact Subtype.ext (h _ (hm i) _ (hm j) _ hb (hi j))
    · intro hij
      subst j
      have ha := hi i
      rw [← he i] at ha
      exact List.mem_toFinset.mp (mem_inter.mp ha).1
  let A := cut (Sparse.host N) L T
  have hid : A.submatrix x y = 1 := by
    ext i j
    change cut (Sparse.host N) L T (x i) (y j) = _
    rw [cut_apply _ (show x i ∈ L from (hx i).choose_spec.1) (ht j),Matrix.one_apply]
    simp only [Sparse.host,Matrix.of_apply,hit]
  have hr := Matrix.rank_submatrix_le A x y
  rw [hid,Matrix.rank_one,Fintype.card_coe] at hr
  exact hr

theorem Blocks.alphabet_le (hu : Undirected N) (h : Blocks (MomentTrace.rows N L T))
    (hl : (cut (Sparse.host N) L T).rank ≤ r) (hb : (cut (Sparse.host N) T L).rank ≤ r) :
    (alphabet N L T).card ≤ 2*r+1 := by
  let X := (MomentTrace.rows N L T).erase ∅
  let Y := (MomentTrace.rows N T L).erase ∅
  have hx : X.card ≤ r := h.minor.trans hl
  have hy : Y.card ≤ r := (Blocks.transpose hu h).minor.trans hb
  have hs : alphabet N L T ⊆ insert ∅ (X ∪ Y) := by
    intro z hz
    by_cases he : z = ∅
    · rw [he]
      exact mem_insert_self _ _
    rcases mem_union.mp ((mem_insert.mp hz).resolve_left he) with h'|h'
    · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨he,h'⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_erase.mpr ⟨he,h'⟩))
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_union_le _ _).trans (by omega))))

end DyadicRank.MomentRediscover
