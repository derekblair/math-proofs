import MathProofs.TomarPencil.ChartIndex

/-! Express each Boolean panel test as agreement of symbols in
exactly one coordinate across different classes. -/
namespace TomarPencil.Mixed

structure Tests (r a : Ix → Ix → ℕ) : Prop where
  first : ∀ i j, i ≠ j → ∃! k, r k i = r k j
  second : ∀ i j, i ≠ j → ∃! k, a k i = a k j
  across : ∀ i j, i ≠ j → ∃! k, r k i = a k j
  diff : ∀ k i, r k i ≠ a k i
  small : ∀ k i, a k i < 3

theorem count_eq {f g : Ix → ℕ} (e : ∃! k, f k = g k) :
    agreements (array3 f) (array3 g) = 1 := by
  obtain ⟨i,h,z⟩ := e
  have eq (k : Ix) : f k = g k ↔ k = i := ⟨z k,fun b => b.symm ▸ h⟩
  rcases three i with rfl|rfl|rfl <;> simp [agreements,array3,same,eq]

theorem test_first {r : Ix → Ix → ℕ}
    (h : ∀ i j, i ≠ j → ∃! k, r k i = r k j) : transversal (panel r) = true := by
  simp only [transversal,trans_panel,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨count_eq (f := fun k => r k 0) (g := fun k => r k 1) (h 0 1 (by decide)),
    count_eq (f := fun k => r k 0) (g := fun k => r k 2) (h 0 2 (by decide))⟩,
    count_eq (f := fun k => r k 1) (g := fun k => r k 2) (h 1 2 (by decide))⟩

namespace Tests
variable {r a : Ix → Ix → ℕ} (h : Tests r a)
include h

theorem cross : crossed (panel r) (panel a) = true := by
  have sep (k : Ix) : different (array3 (r k)) (array3 (a k)) = true := by
    simp only [different,array3,Bool.and_eq_true,bne_iff_ne]
    exact ⟨⟨h.diff k 0,h.diff k 1⟩,h.diff k 2⟩
  have block : apart (panel r) (panel a) = true := by
    simp only [apart,Bool.and_eq_true]
    exact ⟨⟨sep 0,sep 1⟩,sep 2⟩
  have pair (i j : Ix) (ne : i ≠ j) :
      agreements (array3 fun k => r k i) (array3 fun k => a k j) = 1 :=
    count_eq (h.across i j ne)
  simp only [crossed,trans_panel,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨block,test_first h.second⟩,pair 0 1 (by decide)⟩,pair 0 2 (by decide)⟩,
    pair 1 0 (by decide)⟩,pair 1 2 (by decide)⟩,pair 2 0 (by decide)⟩,pair 2 1 (by decide)⟩

theorem companion : Second (panel r) (panel a) := by
  have sm (k : Ix) : bounded (array3 (a k)) := ⟨h.small k 0,h.small k 1,h.small k 2⟩
  exact ⟨sm 0,sm 1,sm 2,h.cross⟩

end Tests

variable {r a b : Ix → Ix → Ix → ℕ}

theorem side_of (h : ∀ k, Tests (r k) (a k)) : Side (cube r) (cube a) :=
  ⟨(h 0).companion,(h 1).companion,(h 2).companion⟩

theorem normal_of (h : ∀ k, Tests (r k) (a k)) (g : ∀ l, Tests (fun k => r k l) (b l))
    (p : ∀ k l, array3 (r k l) ∈ patterns) : NormalGrid (cube r) := by
  have norm (k) : Normal (panel (r k)) :=
    ⟨p k 0,p k 1,p k 2,test_first (h k).first⟩
  refine ⟨norm 0,norm 1,norm 2,?_⟩
  rw [trans_cube]
  simp only [Tri.all,Bool.and_eq_true]
  exact ⟨⟨test_first (g 0).first,test_first (g 1).first⟩,test_first (g 2).first⟩

theorem diagonal_of (h : ∀ d, Tests (fun k => a k (pos d k)) (fun k => b (pos d k) k)) :
    diagonalTest (cube a) (cube b) = true := by
  simp only [diagonalTest,trans_cube,diagonal_cube,Tri.all,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨test_first (h 0).first,test_first (h 1).first⟩,test_first (h 2).first⟩,
    (h 0).cross⟩,(h 1).cross⟩,(h 2).cross⟩

end TomarPencil.Mixed
