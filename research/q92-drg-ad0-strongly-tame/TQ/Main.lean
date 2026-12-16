import TQ.Match

/-! Peter's theorem (R-D board, 2026-12-07): in a finite connected distance-regular graph, every pair `(x,y)`
with `a_{d(x,y)} = 0` is strongly tame. -/

open Finset SimpleGraph

set_option linter.unusedSectionVars false

namespace TQ

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {b c a : ℕ → ℕ}

theorem degree_eq (hG : IsDRG G b c a) (v : V) : G.degree v = b 0 := by
  have h := hG.hb v v
  rw [dist_self] at h
  rw [← card_neighborFinset_eq_degree, ← h]
  congr 1
  ext w
  simp only [mem_filter, mem_neighborFinset, zero_add, iff_self_and]
  exact fun hw => dist_eq_one_iff_adj.2 hw

/-- `a_{d(x,y)} = 0` empties `Γ*_x(y)`. -/
theorem star_eq_empty (hG : IsDRG G b c a) (x y : V) (h0 : a (G.dist x y) = 0) :
    star G x y = ∅ := by
  have h := hG.ha x y
  rw [h0, card_eq_zero, filter_eq_empty_iff] at h
  rw [star, filter_eq_empty_iff]
  intro w hw hd
  exact h hw (by rw [dist_comm]; exact hd)

/-- Every neighbour `w` of `y` with `Γ*_x(y) = ∅` is inward or outward. -/
theorem nbr_cases (hS : star G x y = ∅) {w : V} (hw : w ∈ G.neighborFinset y) :
    G.dist x w + 1 = G.dist x y ∨ G.dist x w = G.dist x y + 1 := by
  have hadj : G.Adj y w := (mem_neighborFinset _ _ _).1 hw
  have hns : w ∉ star G x y := by rw [hS]; exact Finset.notMem_empty w
  simp only [star, mem_filter, not_and] at hns
  have hne : G.dist x w ≠ G.dist x y := fun h => hns hw (by rw [dist_comm]; exact h)
  have hxy : 0 < G.dist x y ∨ G.dist x y = 0 := Nat.eq_zero_or_pos _ |>.symm
  rcases hadj.diff_dist_adj (u := x) with h | h | h
  · exact absurd h hne
  · exact Or.inr h
  · left
    rcases Nat.eq_zero_or_pos (G.dist x y) with h' | h'
    · rw [h'] at h; exact absurd (h.trans (by rw [h'])) hne
    · omega

/-- Inward neighbours of `y` are at distance exactly `d` from every outward neighbour `u` of `x`. -/
theorem inward_dist (hG : IsDRG G b c a) {x y u w : V} (hu : u ∈ plus G y x)
    (hw : w ∈ G.neighborFinset y) (hin : G.dist x w + 1 = G.dist x y) :
    G.dist u w = G.dist x y := by
  simp only [plus, mem_filter, mem_neighborFinset] at hu
  have hux : G.dist u x = 1 := dist_eq_one_iff_adj.2 hu.1.symm
  have hwy : G.dist w y = 1 := dist_eq_one_iff_adj.2 ((mem_neighborFinset _ _ _).1 hw).symm
  have t1 : G.dist u w ≤ G.dist u x + G.dist x w := hG.conn.dist_triangle
  have t2 : G.dist u y ≤ G.dist u w + G.dist w y := hG.conn.dist_triangle
  have hyx : G.dist y x = G.dist x y := dist_comm
  omega

/-- B⁰ count: an outward `u` has exactly `c_{d+1} - c_d` outward partners at distance `d`. -/
theorem key0 (hG : IsDRG G b c a) {x y u : V} (hS : star G x y = ∅) (hu : u ∈ plus G y x) :
    #{w ∈ plus G x y | G.dist u w = G.dist x y} + c (G.dist x y) = c (G.dist x y + 1) := by
  have hdu : G.dist u y = G.dist x y + 1 := by
    simp only [plus, mem_filter] at hu; rw [hu.2, dist_comm]
  have hcu := hG.hc u y
  have hcx := hG.hc x y
  rw [hdu] at hcu
  rw [← hcu, ← hcx, ← card_union_of_disjoint]
  · congr 1
    ext w
    simp only [plus, mem_union, mem_filter]
    constructor
    · rintro (⟨⟨hw, _⟩, h⟩ | ⟨hw, h⟩)
      · exact ⟨hw, by omega⟩
      · exact ⟨hw, by rw [inward_dist hG hu hw h]⟩
    · rintro ⟨hw, h⟩
      rcases nbr_cases hS hw with h' | h'
      · exact Or.inr ⟨hw, h'⟩
      · exact Or.inl ⟨⟨hw, by rw [dist_comm]; exact h'⟩, by omega⟩
  · rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [plus, mem_filter] at h1 h2
    have : G.dist x w = G.dist x y + 1 := by rw [dist_comm]; exact h1.1.2
    omega

/-- B¹ count: an outward `u` has exactly `a_{d+1}` outward partners at distance `d+1`. -/
theorem key1 (hG : IsDRG G b c a) {x y u : V} (hS : star G x y = ∅) (hu : u ∈ plus G y x) :
    #{w ∈ plus G x y | G.dist u w = G.dist x y + 1} = a (G.dist x y + 1) := by
  have hdu : G.dist u y = G.dist x y + 1 := by
    simp only [plus, mem_filter] at hu; rw [hu.2, dist_comm]
  have hau := hG.ha u y
  rw [hdu] at hau
  rw [← hau]
  congr 1
  ext w
  simp only [plus, mem_filter]
  constructor
  · rintro ⟨⟨hw, _⟩, h⟩; exact ⟨hw, h⟩
  · rintro ⟨hw, h⟩
    rcases nbr_cases hS hw with h' | h'
    · have := inward_dist hG hu hw h'; omega
    · exact ⟨⟨hw, by rw [dist_comm]; exact h'⟩, h⟩

/-- Swapped forms of `key0`/`key1`, with the roles of the two sides exchanged. -/
theorem key0' (hG : IsDRG G b c a) {x y w : V} (hS : star G y x = ∅) (hw : w ∈ plus G x y) :
    #{u ∈ plus G y x | G.dist u w = G.dist x y} + c (G.dist x y) = c (G.dist x y + 1) := by
  have h := key0 hG (x := y) (y := x) hS hw
  rw [dist_comm (u := y) (v := x)] at h
  rw [← h]
  congr 2
  ext u; simp only [mem_filter, dist_comm (u := u) (v := w)]

theorem key1' (hG : IsDRG G b c a) {x y w : V} (hS : star G y x = ∅) (hw : w ∈ plus G x y) :
    #{u ∈ plus G y x | G.dist u w = G.dist x y + 1} = a (G.dist x y + 1) := by
  have h := key1 hG (x := y) (y := x) hS hw
  rw [dist_comm (u := y) (v := x)] at h
  rw [← h]
  congr 1
  ext u; simp only [mem_filter, dist_comm (u := u) (v := w)]

/-- **Theorem (Peter).** In a finite connected distance-regular graph, every pair `(x,y)` with
`a_{d(x,y)} = 0` is strongly tame. -/
theorem stronglyTame_of_a_eq_zero (hG : IsDRG G b c a) (x y : V) (h0 : a (G.dist x y) = 0) :
    StronglyTame G x y := by
  have hyx : G.dist y x = G.dist x y := dist_comm
  have hS1 : star G x y = ∅ := star_eq_empty hG x y h0
  have hS2 : star G y x = ∅ := star_eq_empty hG y x (by rw [hyx]; exact h0)
  have hLm1 : Lm G x y = ∅ := by rw [Lm, hS1]; rfl
  have hLm2 : Lm G y x = ∅ := by rw [Lm, hS2]; rfl
  obtain ⟨k, hk⟩ : ∃ k, k = c (G.dist x y + 1) - c (G.dist x y) := ⟨_, rfl⟩
  -- B⁰ is k-biregular on the full outward layers
  have hL0 : ∀ u ∈ plus G y x, #{w ∈ plus G x y | G.dist u w = G.dist x y} = k := by
    intro u hu; have := key0 hG hS1 hu; omega
  have hR0 : ∀ w ∈ plus G x y, #{u ∈ plus G y x | G.dist u w = G.dist x y} = k := by
    intro w hw; have := key0' hG hS2 hw; omega
  have mL0 : ∀ u, u ∈ L0 G y x ↔ u ∈ plus G y x ∧ ∃ w ∈ plus G x y, G.dist u w = G.dist x y := by
    intro u; simp only [L0, mem_filter, hyx]
  have mR0 : ∀ w, w ∈ L0 G x y ↔ w ∈ plus G x y ∧ ∃ u ∈ plus G y x, G.dist u w = G.dist x y := by
    intro w; simp only [L0, mem_filter, dist_comm (u := w)]
  have pm0 := hasPM_nonisolated (plus G y x) (plus G x y) (L0 G y x) (L0 G x y)
    (fun u w => G.dist u w = G.dist x y) k hL0 hR0 mL0 mR0
  -- B¹
  have pm1 : HasPM (Lp G y x) (Lp G x y) (fun u w => G.dist u w = G.dist x y + 1) := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have e1 : L0 G y x = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro u hu
        obtain ⟨hu, w, hw, h⟩ := (mL0 u).1 hu
        have := hL0 u hu; rw [hk0, card_eq_zero, filter_eq_empty_iff] at this
        exact this hw h
      have e2 : L0 G x y = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro w hw
        obtain ⟨hw, u, hu, h⟩ := (mR0 w).1 hw
        have := hR0 w hw; rw [hk0, card_eq_zero, filter_eq_empty_iff] at this
        exact this hu h
      apply hasPM_nonisolated (plus G y x) (plus G x y) _ _ _ (a (G.dist x y + 1))
        (fun u hu => key1 hG hS1 hu) (fun w hw => key1' hG hS2 hw)
      · intro u; simp only [Lp, e1, e2, sdiff_empty, mem_filter, hyx]
      · intro w; simp only [Lp, e1, e2, sdiff_empty, mem_filter, dist_comm (u := w)]
    · have f1 : plus G y x \ L0 G y x = ∅ := by
        rw [sdiff_eq_empty_iff_subset]; intro u hu
        have := hL0 u hu
        obtain ⟨w, hw⟩ := card_pos.1 (this ▸ hkpos)
        exact (mL0 u).2 ⟨hu, w, (mem_filter.1 hw).1, (mem_filter.1 hw).2⟩
      have f2 : plus G x y \ L0 G x y = ∅ := by
        rw [sdiff_eq_empty_iff_subset]; intro w hw
        have := hR0 w hw
        obtain ⟨u, hu⟩ := card_pos.1 (this ▸ hkpos)
        exact (mR0 w).2 ⟨hw, u, (mem_filter.1 hu).1, (mem_filter.1 hu).2⟩
      apply hasPM_of_eq_empty
      · rw [Lp, f1]; rfl
      · rw [Lp, f2]; rfl
  refine ⟨⟨by rw [degree_eq hG, degree_eq hG], ?_, pm0, pm1⟩, ?_⟩
  · rw [hLm1, hLm2]; exact hasPM_empty _
  · obtain ⟨Cm, hCm⟩ := exists_minVC (Lm G y x) (Lm G x y) (fun u v => G.dist u v = G.dist x y - 1)
    obtain ⟨Cp, hCp⟩ := exists_minVC (Lp G y x) (Lp G x y) (fun u v => G.dist u v = G.dist x y + 1)
    refine ⟨Cm, Cp, hCm, hCp, ?_⟩
    rintro u - w - (⟨hu, -⟩ | ⟨-, hw⟩)
    · rw [hS2] at hu; exact absurd hu (Finset.notMem_empty u)
    · rw [hS1] at hw; exact absurd hw (Finset.notMem_empty w)

end TQ
