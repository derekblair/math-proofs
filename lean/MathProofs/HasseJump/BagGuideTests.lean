import MathProofs.HasseJump.BagGuideCentroid
import MathProofs.HasseJump.BagGuideCover
import MathProofs.HasseJump.BagGuideBranch

/-! # The two tests of the guide search against a witnessing layout

The guide search pads the boundary of the current set `U` to `4t+1` marks and looks
for a set `S` of at most `t` names by two tests. The first test colours the marks
into deleted names and two sides of at most `3t` marks each and seeks a cut off
both sides that keeps the sides apart in the residual graph. The second test
protects `2t+1` marks and seeks a set off them whose residual component at every
protected mark has at most `p` vertices. Both tests run in the graph induced on
`U`.

Given a layout of `U` whose blocks have at most `p` vertices, one of the tests
succeeds. Assign the marks to the leaves of the layout and choose a centroid. At a
fork some branch has at most `2t` marks and at most `3t` marks above it, and its
crossing cover is the cut of the first test with its own marks deleted. At a leaf
the marks off the crossing cover either fit in one side of the first test, or
`2t+1` of them survive as the protected marks of the second test, whose residual
components the cover confines to the block.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour Select

variable {n : ℕ} {G : Fin n → Fin n → Bool} {W E X : Area n} {t p : ℕ}

/-- The first test: the marks split into deleted names `Z` and two sides `A` and
`B` of at most `3t` marks each, and a cut `X` off both sides, of size at most `t`
together with `Z`, keeps the sides apart in the residual graph. -/
def First (G : Fin n → Fin n → Bool) (W : Area n) (t : ℕ) : Prop :=
  ∃ Z A B X : Area n, Z ∪ A ∪ B = W ∧ Disjoint Z A ∧ Disjoint Z B ∧ Disjoint A B ∧
    A.card ≤ 3*t ∧ B.card ≤ 3*t ∧ Disjoint A X ∧ Disjoint B X ∧ (Z ∪ X).card ≤ t ∧
    ∀ a ∈ A, ∀ b ∈ B, ¬ Link G (univ \ (Z ∪ X)) a b

/-- The second test: `2t+1` protected marks `Y` and a set `S` of at most `t` names
avoiding `Y` whose residual component at every protected mark has at most `p`
vertices. -/
def Second (G : Fin n → Fin n → Bool) (W : Area n) (t p : ℕ) : Prop :=
  ∃ Y S : Area n, Y ⊆ W ∧ Y.card = 2*t+1 ∧ S.card ≤ t ∧ Solution G Y S p

/-- The crossing cover of a region with at most `3t` marks inside it and at most
`3t` marks outside it passes the first test: its own marks are the deleted names
and it is the cut. -/
theorem first_of_cover (g : Guards G E X) (size : X.card ≤ t) (near : (W ∩ E).card ≤ 3*t)
    (far : (W \ E).card ≤ 3*t) : First G W t := by
  refine ⟨W ∩ X, (W ∩ E) \ X, (W \ E) \ X, X, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    constructor
    · rintro (h | ⟨⟨hW, _⟩, _⟩)
      · rcases h with ⟨hW, _⟩ | ⟨⟨hW, _⟩, _⟩
        · exact hW
        · exact hW
      · exact hW
    · intro hW
      by_cases hX : x ∈ X
      · exact Or.inl (Or.inl ⟨hW, hX⟩)
      by_cases hE : x ∈ E
      · exact Or.inl (Or.inr ⟨⟨hW, hE⟩, hX⟩)
      · exact Or.inr ⟨⟨hW, hE⟩, hX⟩
  · exact disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  · exact disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  · exact disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_sdiff.mp h2).1).2 (mem_inter.mp (mem_sdiff.mp h1).1).2
  · exact (card_le_card Finset.sdiff_subset).trans near
  · exact (card_le_card Finset.sdiff_subset).trans far
  · exact disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 h2
  · exact disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 h2
  · rw [union_eq_right.mpr inter_subset_right]
    exact size
  · intro a ha b hb
    rw [union_eq_right.mpr inter_subset_right]
    exact Guards.classes g ha (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hb).1).1,
      fun h => (mem_union.mp h).elim (mem_sdiff.mp (mem_sdiff.mp hb).1).2 (mem_sdiff.mp hb).2⟩)

/-- What guards a region in a graph also guards it in a graph induced on a set. -/
theorem Guards.induced (g : Guards G E X) (U : Area n) : Guards (induced G U) E X :=
  fun u hu v hv e => g u hu v hv (induced_iff.mp e).2.2

/-- A thin region of a graph is thin in every induced subgraph. -/
theorem Thin.induced (thin : Thin G t E) (U : Area n) : Thin (induced G U) t E := by
  obtain ⟨X, g, size⟩ := thin
  exact ⟨X, Guards.induced g U, size⟩

/-- A cover confines the residual components of its region: nothing off the cover
is linked through the complement of the cover from inside the region to a name
outside it. -/
theorem Guards.confine (g : Guards G E X) {y : Fin n} (hy : y ∈ E) (off : y ∉ X) :
    sideOf G univ X y ⊆ E := by
  intro v hv
  obtain ⟨mv, rel⟩ := Detour.mem_sideOf.mp hv
  rcases rel with eq | link
  · exact eq ▸ hy
  · by_contra out
    obtain ⟨xs, r, ok⟩ := link
    exact Route.covered g r (fun z hz => (mem_sdiff.mp (ok z hz)).2) off (mem_sdiff.mp mv).2 hy out

/-- At a leaf with a crossing cover: the marks off the cover either fit in one
side of the first test, or enough of them survive to be protected in the second
test, whose residual components the cover confines to the block. -/
theorem leaf_tests (g : Guards G E X) (size : X.card ≤ t) (block : E.card ≤ p)
    (above : (W \ E).card ≤ 2*t) : First G W t ∨ Second G W t p := by
  by_cases few : (W ∩ E).card ≤ 3*t
  · exact Or.inl (first_of_cover g size few (by omega))
  · right
    have count : 2*t+1 ≤ ((W ∩ E) \ X).card := by
      have split := card_sdiff_add_card_inter (W ∩ E) X
      have le := card_le_card (inter_subset_right : (W ∩ E) ∩ X ⊆ X)
      omega
    obtain ⟨Y, sub, card⟩ := Finset.exists_subset_card_eq count
    refine ⟨Y, X, (sub.trans Finset.sdiff_subset).trans inter_subset_left, card, size,
      fun y hy => (mem_sdiff.mp (sub hy)).2, ?_⟩
    intro y hy
    exact (card_le_card (Guards.confine g (mem_inter.mp (mem_sdiff.mp (sub hy)).1).2
      (mem_sdiff.mp (sub hy)).2)).trans block

/-- Every subtree of a realizing tree realizes. -/
theorem Realizes.node {L : Finset (Area n)} {tr : Tree n} (r : Realizes G t L tr)
    {q : List Bool} {sub : Tree n} (h : Guide.node tr q = some sub) : Realizes G t L sub := by
  induction tr generalizing q sub with
  | leaf C =>
    cases q with
    | nil =>
      simp only [Guide.node] at h
      have eq : sub = .leaf C := Option.some.inj h.symm
      subst eq
      exact r
    | cons b q => cases b <;> simp [Guide.node] at h
  | fork l rr ihl ihr =>
    cases q with
    | nil =>
      simp only [Guide.node] at h
      have eq : sub = .fork l rr := Option.some.inj h.symm
      subst eq
      exact ⟨r.1, r.2.1, ihl r.2.2.1 (q := []) (sub := l) (by simp [Guide.node]),
        ihr r.2.2.2 (q := []) (sub := rr) (by simp [Guide.node])⟩
    | cons b q =>
      cases b
      · simp only [Guide.node] at h
        exact ihl r.2.2.1 h
      · simp only [Guide.node] at h
        exact ihr r.2.2.2 h

/-- The region of a subtree below the root is a side of the fork above it, so it
is thin. -/
theorem Realizes.parent_thin {L : Finset (Area n)} {tr : Tree n} (r : Realizes G t L tr)
    {q : List Bool} {sub : Tree n} (h : Guide.node tr q = some sub) (ne : q ≠ []) :
    Thin G t (Guide.region sub) := by
  induction tr generalizing q with
  | leaf C =>
    cases q with
    | nil => exact (ne rfl).elim
    | cons b q => cases b <;> simp [Guide.node] at h
  | fork l rr ihl ihr =>
    cases q with
    | nil => exact (ne rfl).elim
    | cons b q =>
      cases b
      · simp only [Guide.node] at h
        by_cases ht : q = []
        · subst ht
          simp only [Guide.node] at h
          have eq : sub = l := (Option.some.inj h).symm
          subst eq
          exact r.1
        · exact ihl r.2.2.1 h ht
      · simp only [Guide.node] at h
        by_cases ht : q = []
        · subst ht
          simp only [Guide.node] at h
          have eq : sub = rr := (Option.some.inj h).symm
          subst eq
          exact r.2.1
        · exact ihr r.2.2.2 h ht

/-- A witnessing layout with blocks of at most `p` vertices makes one of the two
tests succeed in the induced graph. -/
theorem Layout.tests {L : Finset (Area n)} {U : Area n} (layout : Layout G t L U)
    (blocks : ∀ C ∈ L, C.card ≤ p) (inside : W ⊆ U) (marks : W.card = 4*t+1) :
    First (induced G U) W t ∨ Second (induced G U) W t p := by
  obtain ⟨tr, reg, r⟩ := Layout.tree layout
  have cover : W ⊆ region tr := by rw [reg]; exact inside
  have above : Above W (region tr) := by
    unfold Above
    rw [sdiff_eq_empty_iff_subset.2 cover]
    simp
  obtain ⟨q, sub, pos, ab, bal⟩ := tr.centroid above
  have rsub := r.node pos
  have centroid : Centroid W tr q := ⟨sub, pos, ab, bal⟩
  cases sub with
  | leaf C =>
    have mem : C ∈ L := rsub
    obtain ⟨above2, _⟩ := centroid.leaf_marks marks pos
    by_cases hq : q = []
    · subst hq
      simp only [Guide.node] at pos
      have trl : tr = .leaf C := Option.some.inj pos
      have UC : U = C := by rw [← reg, trl]; rfl
      have g : Guards (induced G U) C ∅ := fun _ _ v hv e => (hv (UC ▸ (induced_iff.mp e).2.1)).elim
      exact leaf_tests g (by simp) (blocks _ mem) above2
    · obtain ⟨X₀, g, size⟩ := r.parent_thin pos hq
      exact leaf_tests (Guards.induced g U) size (blocks _ mem) above2
  | fork l rr =>
    by_cases hq : q = []
    · subst hq
      exact (centroid.fork_not_root cover marks pos).elim
    · have thin := r.parent_thin pos hq
      have thinl := rsub.1
      have thinr := rsub.2.1
      rcases centroid.edge marks pos with ⟨far, near, _⟩ | ⟨far, near, _⟩ | ⟨far, near, _⟩
      · exact Or.inl (first_of_cover (Thin.induced thinl U).choose_spec.1
          (Thin.induced thinl U).choose_spec.2 (by omega) far)
      · exact Or.inl (first_of_cover (Thin.induced thinr U).choose_spec.1
          (Thin.induced thinr U).choose_spec.2 (by omega) far)
      · exact Or.inl (first_of_cover (Thin.induced thin U).choose_spec.1
          (Thin.induced thin U).choose_spec.2 far (by omega))

end HasseJump.Frontier.Detour.Guide
