import MathProofs.DyadicRank.MomentObstructionPairs

/-! The root has a permutation matrix on the two halves.
No descendant can have larger rank, even for another host. -/
noncomputable section
namespace DyadicRank.MomentObstruction
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {r : ℕ}

theorem cut_rows (A : Mat V) (s t : Finset V) : (cut A s t).rank ≤ s.card := by
  rw [rank_cut]
  exact (Matrix.rank_le_card_height _).trans_eq (Fintype.card_coe _)

theorem half_bounds (A : Mat V) (d : ℕ) (vs : List V) (hs : vs.length ≤ 2*r) :
    bounded A r d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    intro _
    have hl : (left vs).length ≤ r := by simp only [left,List.length_take]; omega
    have hr : (right vs).length ≤ r := by simp only [right,List.length_drop]; omega
    exact ⟨(cut_rows _ _ _).trans ((left vs).toFinset_card_le.trans hl),
      (cut_rows _ _ _).trans ((right vs).toFinset_card_le.trans hr),
      ih _ (by omega),ih _ (by omega)⟩

theorem paired_rank {s t : Finset V} {f : V → V} (hf : Paired f s t) :
    (cut (Sparse.host (links f)) s t).rank = s.card := by
  let A := cut (Sparse.host (links f)) s t
  let u (i : ↥s) := i.val
  let v (i : ↥s) := f i.val
  have he : A.submatrix u v = 1 := by
    ext i j
    change cut (Sparse.host (links f)) s t i.val (f j.val) = _
    rw [cut_apply _ i.property (hf.across _ j.property),Matrix.one_apply]
    by_cases h : i = j
    · subst j
      simp [Sparse.host,links]
    · have hn : f j.val ≠ f i.val := fun e => h (Subtype.ext (hf.turn.injective e.symm))
      simp [Sparse.host,links,h,hn]
  have hr := Matrix.rank_submatrix_le A u v
  rw [he,Matrix.rank_one,Fintype.card_coe] at hr
  exact le_antisymm (cut_rows _ _ _) hr

set_option maxHeartbeats 800000 in
theorem matching (o : Order (Fin (2*r))) (hr : 1 ≤ r) :
    ∃ f : Fin (2*r) → Fin (2*r),
      Paired f (left o.vertices).toFinset (right o.vertices).toFinset ∧
      (∀ x, x ∉ links f x) ∧ Arena.entries (links f) = 2*r ∧
      bounded (Sparse.host (links f)) r (depth o) o.vertices ∧
      (cut (Sparse.host (links f)) (left o.vertices).toFinset (right o.vertices).toFinset).rank = r ∧
      ∀ p, (2*r+1)^(2+p) ≤ (MomentKey.program o (links f) p).expr.size := by
  obtain ⟨hl,ht,hd⟩ := shores o.nodup
  have h₁ : (left o.vertices).toFinset.card = r := by
    rw [List.toFinset_card_of_nodup hl,left,List.length_take,Arena.length_eq]
    omega
  have h₂ : (right o.vertices).toFinset.card = r := by
    rw [List.toFinset_card_of_nodup ht,right,List.length_drop,Arena.length_eq]
    omega
  have hu := (Sparse.partition o.vertices).trans o.covers
  obtain ⟨f,hf⟩ := partners hu hd (h₁.trans h₂.symm)
  refine ⟨f,hf,?_,?_,half_bounds _ _ _ (Arena.length_eq o).le,(paired_rank hf).trans h₁,?_⟩
  · intro x
    simp [links,(hf.apart x).symm]
  · simp [Arena.entries,links]
  · intro p
    have ha := alphabet_size hu hf
    rw [Fintype.card_fin] at ha
    exact (Nat.pow_le_pow_left ha _).trans (root_length o (links f) p (by omega))

end DyadicRank.MomentObstruction
