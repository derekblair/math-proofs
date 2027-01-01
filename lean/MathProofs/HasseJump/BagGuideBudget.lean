import MathProofs.HasseJump.BagGuideTests

/-! # The budget of the two guide tests

A successful first test deletes its deleted names together with its cut, a set `S`
of at most `t` names; with the marks this is a bag of at most `5t+1` names. Every
residual component of `S` meets the marks on one side only, so it has at most `3t`
marks and the boundary of its child has at most `4t` names.

A successful second test returns a set `S` of at most `t` names off the protected
marks. The residual components at the protected marks have at most `p` vertices and
become private leaves. Every other residual component misses the protected marks,
so it has at most `2t` marks and the boundary of its child has at most `3t` names.

In the graph induced on `U`, every residual component at a name of `U` lies in `U`.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour

variable {n : ℕ} {G : Fin n → Fin n → Bool} {W Y S Z X A B U : Area n} {t p : ℕ}

/-- Two distinct names of one residual component are linked through the complement
of the deleted names. -/
theorem sideOf.link (sym : ∀ u v, G u v = G v u) {S : Area n} {v a b : Fin n}
    (hv : v ∈ univ \ S) (ha : a ∈ sideOf G univ S v) (hb : b ∈ sideOf G univ S v)
    (ne : a ≠ b) : Link G (univ \ S) a b := by
  obtain ⟨_, relA⟩ := Detour.mem_sideOf.mp ha
  obtain ⟨_, relB⟩ := Detour.mem_sideOf.mp hb
  rcases relA with eqA | lA
  · rcases relB with eqB | lB
    · exact (ne (eqA.trans eqB.symm)).elim
    · rw [eqA]; exact lB
  · rcases relB with eqB | lB
    · rw [eqB]; exact lA.flip sym
    · exact ((lA.flip sym).trans lB hv)

/-- The residual component is the same from every one of its names. -/
theorem sideOf.same (sym : ∀ u v, G u v = G v u) {S : Area n} {y v : Fin n}
    (hy : y ∈ univ \ S) (hv : v ∈ sideOf G univ S y) : sideOf G univ S v = sideOf G univ S y := by
  obtain ⟨hvI, rel⟩ := Detour.mem_sideOf.mp hv
  rcases rel with eq | l
  · exact eq ▸ rfl
  · ext w
    rw [Detour.mem_sideOf, Detour.mem_sideOf]
    constructor
    · rintro ⟨hwI, hw⟩
      refine ⟨hwI, ?_⟩
      rcases hw with eq' | lw
      · exact Or.inr (eq' ▸ l)
      · exact Or.inr (l.trans lw hvI)
    · rintro ⟨hwI, hw⟩
      refine ⟨hwI, ?_⟩
      rcases hw with eq' | lw
      · exact Or.inr (eq' ▸ l.flip sym)
      · exact Or.inr ((l.flip sym).trans lw hy)

/-- Every name of a residual component lies off the deleted names. -/
theorem sideOf_subset (G : Fin n → Fin n → Bool) (S : Area n) (v : Fin n) :
    sideOf G univ S v ⊆ univ \ S := fun _ h => (Detour.mem_sideOf.mp h).1

/-- Both ends of a route of the graph induced on `U` are names of `U`. -/
theorem Route.induced_ends {t v : Fin n} {xs : List (Fin n)} (r : Route (induced G U) t v xs) :
    t ∈ U ∧ v ∈ U := by
  cases r with
  | edge e => exact ⟨(induced_iff.mp e).2.1, (induced_iff.mp e).1⟩
  | step e r => exact ⟨Route.induced_ends r |>.1, (induced_iff.mp e).1⟩

/-- In the graph induced on `U`, the residual component at a name of `U` lies in `U`. -/
theorem sideOf_induced_subset {S : Area n} {v : Fin n} (hv : v ∈ U) :
    sideOf (induced G U) univ S v ⊆ U := by
  intro w hw
  obtain ⟨_, rel⟩ := Detour.mem_sideOf.mp hw
  rcases rel with eq | link
  · exact eq ▸ hv
  · obtain ⟨xs, r, _⟩ := link
    exact (Route.induced_ends r).1

/-- The set `Z ∪ X` of a successful first test bounds the marks of every residual
component: the component meets at most one of the two sides. -/
theorem First.set_budget (sym : ∀ u v, G u v = G v u) (split : Z ∪ A ∪ B = W)
    (dAB : Disjoint A B) (cA : A.card ≤ 3*t) (cB : B.card ≤ 3*t)
    (apart : ∀ a ∈ A, ∀ b ∈ B, ¬ Link G (univ \ (Z ∪ X)) a b) {v : Fin n}
    (hv : v ∈ univ \ (Z ∪ X)) :
    ((sideOf G univ (Z ∪ X) v) ∩ W).card ≤ 3*t := by
  have offZ : ∀ w ∈ sideOf G univ (Z ∪ X) v, w ∉ Z := fun w hw hz =>
    (mem_sdiff.mp (sideOf_subset G _ v hw)).2 (mem_union_left _ hz)
  have sides : ∀ w ∈ sideOf G univ (Z ∪ X) v ∩ W, w ∈ A ∨ w ∈ B ∨ w ∈ Z := by
    intro w hw
    rcases mem_union.mp (split ▸ (mem_inter.mp hw).2) with h | h
    · rcases mem_union.mp h with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · exact Or.inr (Or.inl h)
  by_cases hitA : ∃ a ∈ sideOf G univ (Z ∪ X) v, a ∈ A
  · obtain ⟨a, haD, haA⟩ := hitA
    have ab : ∀ b ∈ B, a ≠ b := fun b hb h => disjoint_left.mp dAB haA (h ▸ hb)
    have sub : sideOf G univ (Z ∪ X) v ∩ W ⊆ A := by
      intro w hw
      rcases sides w hw with h | h | h
      · exact h
      · exact (apart a haA w h (sideOf.link sym hv haD (mem_inter.mp hw).1 (ab w h))).elim
      · exact (offZ w (mem_inter.mp hw).1 h).elim
    exact (card_le_card sub).trans cA
  · have sub : sideOf G univ (Z ∪ X) v ∩ W ⊆ B := by
      intro w hw
      rcases sides w hw with h | h | h
      · exact (hitA ⟨w, mem_inter.mp hw |>.1, h⟩).elim
      · exact h
      · exact (offZ w (mem_inter.mp hw).1 h).elim
    exact (card_le_card sub).trans cB

/-- A successful first test deletes `Z ∪ X`: a set of at most `t` names such that
every residual component has at most `3t` marks. -/
theorem First.budget (sym : ∀ u v, G u v = G v u) (first : First G W t) :
    ∃ S, S.card ≤ t ∧ ∀ v ∈ univ \ S, ((sideOf G univ S v) ∩ W).card ≤ 3*t := by
  obtain ⟨Z, A, B, X, split, dZA, dZB, dAB, cA, cB, dAX, dBX, size, apart⟩ := first
  exact ⟨Z ∪ X, size, fun v hv => First.set_budget sym split dAB cA cB apart hv⟩

/-- The bag of a successful test has at most `5t+1` names. -/
theorem bag_size (marks : W.card = 4*t+1) (size : S.card ≤ t) : (W ∪ S).card ≤ 5*t+1 :=
  (card_union_le _ _).trans (by rw [marks]; omega)

/-- A successful first test gives a bag of at most `5t+1` names, and every child
has at most `4t` boundary names. -/
theorem First.child (sym : ∀ u v, G u v = G v u) (first : First G W t) (marks : W.card = 4*t+1) :
    ∃ S, S.card ≤ t ∧ (W ∪ S).card ≤ 5*t+1 ∧ ∀ v ∈ univ \ S,
      (((sideOf G univ S v) ∩ W) ∪ S).card ≤ 4*t := by
  obtain ⟨S, size, low⟩ := first.budget sym
  refine ⟨S, size, bag_size marks size, fun v hv => ?_⟩
  exact (card_union_le _ _).trans (by have := low v hv; omega)

/-- A solution of the second test bounds its residual components: those meeting
the protected marks have at most `p` vertices, the others at most `2t` marks. -/
theorem Solution.set_budget (sym : ∀ u v, G u v = G v u) (subY : Y ⊆ W) (cardY : Y.card = 2*t+1)
    (marks : W.card = 4*t+1) (sol : Solution G Y S p) (v : Fin n) (hv : v ∈ univ \ S) :
    (¬ Disjoint (sideOf G univ S v) Y ∧ (sideOf G univ S v).card ≤ p) ∨
    (Disjoint (sideOf G univ S v) Y ∧ ((sideOf G univ S v) ∩ W).card ≤ 2*t) := by
  by_cases hit : Disjoint (sideOf G univ S v) Y
  · right
    refine ⟨hit, ?_⟩
    have sub : sideOf G univ S v ∩ W ⊆ W \ Y := by
      intro w hw
      refine mem_sdiff.mpr ⟨mem_inter.mp hw |>.2, fun hY => ?_⟩
      exact disjoint_left.mp hit (mem_inter.mp hw).1 hY
    have count := card_le_card sub
    have split := card_sdiff_add_card_inter W Y
    rw [inter_eq_right.2 subY] at split
    omega
  · left
    refine ⟨hit, ?_⟩
    obtain ⟨y, hyv, hyY⟩ := Finset.not_disjoint_iff.mp hit
    have hyI : y ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, sol.1 y hyY⟩
    have yside : v ∈ sideOf G univ S y := by
      refine Detour.mem_sideOf.mpr ⟨hv, ?_⟩
      rcases (Detour.mem_sideOf.mp hyv).2 with eq | l
      · exact Or.inl eq.symm
      · exact Or.inr (l.flip sym)
    rw [sideOf.same sym hyI yside]
    exact sol.2 y hyY

/-- A successful second test returns the protected marks and a set of at most `t`
names. The residual components meeting the marks have at most `p` vertices and
every other residual component has at most `2t` marks. -/
theorem Second.budget (sym : ∀ u v, G u v = G v u) (second : Second G W t p)
    (marks : W.card = 4*t+1) :
    ∃ Y S, Y.card = 2*t+1 ∧ S.card ≤ t ∧ ∀ v ∈ univ \ S,
      (¬ Disjoint (sideOf G univ S v) Y ∧ (sideOf G univ S v).card ≤ p) ∨
      (Disjoint (sideOf G univ S v) Y ∧ ((sideOf G univ S v) ∩ W).card ≤ 2*t) := by
  obtain ⟨Y, S, subY, cardY, size, sol⟩ := second
  exact ⟨Y, S, cardY, size, fun v hv => Solution.set_budget sym subY cardY marks sol v hv⟩

/-- A successful second test gives a bag of at most `5t+1` names. Every child
either is private, with at most `p` vertices, or has at most `3t` boundary names. -/
theorem Second.child (sym : ∀ u v, G u v = G v u) (second : Second G W t p)
    (marks : W.card = 4*t+1) :
    ∃ Y S, Y.card = 2*t+1 ∧ S.card ≤ t ∧ (W ∪ S).card ≤ 5*t+1 ∧ ∀ v ∈ univ \ S,
      ((sideOf G univ S v).card ≤ p ∧ ¬ Disjoint (sideOf G univ S v) Y) ∨
      (((sideOf G univ S v) ∩ W ∪ S).card ≤ 3*t ∧ Disjoint (sideOf G univ S v) Y) := by
  obtain ⟨Y, S, cardY, size, split⟩ := second.budget sym marks
  refine ⟨Y, S, cardY, size, bag_size marks size, ?_⟩
  intro v hv
  rcases split v hv with ⟨hit, small⟩ | ⟨miss, low⟩
  · exact Or.inl ⟨small, hit⟩
  · exact Or.inr ⟨(card_union_le _ _).trans (by omega), miss⟩

/-- Either successful test gives a bag of at most `5t+1` names, and every child
either is private, with at most `p` vertices, or has at most `4t` boundary names and
at most `3t` marks. -/
theorem tests_budget (sym : ∀ u v, G u v = G v u) (marks : W.card = 4*t+1)
    (test : First G W t ∨ Second G W t p) :
    ∃ S, S.card ≤ t ∧ (W ∪ S).card ≤ 5*t+1 ∧ ∀ v ∈ univ \ S,
      (sideOf G univ S v).card ≤ p ∨
      (((sideOf G univ S v) ∩ W).card ≤ 3*t ∧ ((sideOf G univ S v) ∩ W ∪ S).card ≤ 4*t) := by
  rcases test with first | second
  · obtain ⟨S, size, low⟩ := first.budget sym
    refine ⟨S, size, bag_size marks size, fun v hv => Or.inr ⟨low v hv, ?_⟩⟩
    exact (card_union_le _ _).trans (by have := low v hv; omega)
  · obtain ⟨Y, S, _, size, split⟩ := second.budget sym marks
    refine ⟨S, size, bag_size marks size, fun v hv => ?_⟩
    rcases split v hv with ⟨hit, small⟩ | ⟨miss, low⟩
    · exact Or.inl small
    · refine Or.inr ⟨low.trans (by omega), ?_⟩
      have bound : ((sideOf G univ S v ∩ W) ∪ S).card ≤ 3*t :=
        (card_union_le _ _).trans (by have := low; have := size; omega)
      exact bound.trans (by omega : 3 * t ≤ 4 * t)

end HasseJump.Frontier.Detour.Guide
