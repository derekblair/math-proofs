import GainHundredArithmetic
import PathDensityTheorem

namespace StrongCliqueWeighted
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Handshake identity for the local neighbor counts in an induced set. -/
theorem sum_local_degree_eq_twice (B : SimpleGraph V) [DecidableRel B.Adj] (I : Finset V) :
    (∑ x ∈ I, (I.filter (B.Adj x)).card) = 2*(insideEdges B.edgeFinset I).card := by
  classical
  let E := insideEdges B.edgeFinset I
  have hE : ∀ e ∈ E, ∀ x ∈ e, x ∈ I := fun e he ↦ (mem_insideEdges.mp he).2
  have hhit : hitEdges E I = E := by
    ext e
    constructor
    · exact fun h ↦ (mem_hitEdges.mp h).1
    · intro he
      induction e using Sym2.ind with
      | h a b =>
        exact mem_hitEdges.mpr ⟨he,a,hE _ he _ (by simp),by simp⟩
  have hins : insideEdges E I = E := by
    ext e
    exact ⟨fun h ↦ (mem_insideEdges.mp h).1,fun h ↦ mem_insideEdges.mpr ⟨h,hE _ h⟩⟩
  have hindeg (x : V) (hx : x ∈ I) :
      incEdges E x = (I.filter (B.Adj x)).image (fun y ↦ s(x,y)) := by
    ext e
    constructor
    · intro he
      obtain ⟨heE,hxe⟩ := mem_incEdges.mp he
      have heB := (mem_insideEdges.mp heE).1
      induction e using Sym2.ind with
      | h a b =>
        rcases Sym2.mem_iff.mp hxe with hxa | hxb
        · subst x
          exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr
            ⟨hE _ heE b (by simp),SimpleGraph.mem_edgeFinset.mp heB⟩,rfl⟩
        · subst x
          exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr
            ⟨hE _ heE a (by simp),(show B.Adj a b from SimpleGraph.mem_edgeFinset.mp heB).symm⟩,
            Sym2.eq_swap⟩
    · intro he
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hyI,hxy⟩ := Finset.mem_filter.mp hy
      refine mem_incEdges.mpr ⟨mem_insideEdges.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hxy, ?_⟩,by simp⟩
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
  have hcount (x : V) (hx : x ∈ I) : (I.filter (B.Adj x)).card = (incEdges E x).card := by
    rw [hindeg x hx]
    exact (Finset.card_image_of_injective _ (fun y z hz ↦ by simp at hz; aesop)).symm
  rw [Finset.sum_congr rfl hcount, sum_incidence_cut E I
    (fun e he ↦ ambient_no_diagonal B e (mem_insideEdges.mp he).1),hhit,hins]
  change E.card+E.card = 2*E.card
  omega

/-- Threshold high missing-degree vertices using the path extremal bound. -/
theorem high_missing_set_bound (B : SimpleGraph V) [DecidableRel B.Adj] (I : Finset V)
    (l : ℕ) (hl : 0 < l)
    (hpath : ∀ t, PathDensity.InSetPath B.Adj I t → t.length ≤ l+1) :
    let X := I.filter fun x ↦ (21*I.card)/100 < (I.filter (B.Adj x)).card
    21*X.card < 100*l := by
  classical
  let D := (21*I.card)/100
  let X := I.filter fun x ↦ D < (I.filter (B.Adj x)).card
  have h₁ : X.card*(D+1) ≤ ∑ x ∈ X, (I.filter (B.Adj x)).card := by
    calc
      X.card*(D+1) = ∑ _ ∈ X, (D+1) := by simp
      _ ≤ ∑ x ∈ X, (I.filter (B.Adj x)).card := by
        apply Finset.sum_le_sum
        intro x hx
        change x ∈ I.filter (fun u ↦ D < (I.filter (B.Adj u)).card) at hx
        exact Nat.succ_le_of_lt (Finset.mem_filter.mp hx).2
  have h₂ : (∑ x ∈ X, (I.filter (B.Adj x)).card) ≤
      ∑ x ∈ I, (I.filter (B.Adj x)).card := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)
  rw [sum_local_degree_eq_twice] at h₂
  have h₃ := (h₁.trans h₂).trans (PathDensity.erdos_gallai_path_in_finset B I l hpath)
  rw [Nat.mul_comm X.card (D+1),Nat.mul_comm I.card l] at h₃
  exact gain_hundred_removed_lt I.card l X.card hl h₃

/-- A maximum missing-edge matching in the low-degree set either has
the desired size, or its endpoints together with X cover all missing edges. -/
theorem finite_cover_or_matching (B : SimpleGraph V) [DecidableRel B.Adj]
    (I X : Finset V) (hX : X ⊆ I) (l : ℕ) :
    (∃ C : Finset V, C ⊆ I ∧ C.card+2 ≤ 2*l+3*X.card ∧
      ∀ a ∈ I \ C, ∀ b ∈ I \ C, ¬ B.Adj a b) ∨
    (∃ M : Finset (Sym2 V), EdgeMatching B M ∧ l+X.card ≤ M.card ∧
      ∀ e ∈ M, ∀ a ∈ e, a ∈ I \ X) := by
  classical
  let S := I \ X
  let K : SimpleGraph V := {
    Adj := fun x y ↦ B.Adj x y ∧ x ∈ S ∧ y ∈ S
    symm := ⟨by intro a b h; exact ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨by intro a h; exact B.irrefl h.1⟩ }

  letI : DecidableRel K.Adj := Classical.decRel _
  obtain ⟨M,hM⟩ := exists_max_edge_matching K
  have hS (e : Sym2 V) (he : e ∈ M) : e ∈ B.edgeSet ∧ ∀ a ∈ e, a ∈ S := by
    have h := hM.1.1 e he
    induction e using Sym2.ind with
    | h a b =>
      have he' : B.Adj a b ∧ a ∈ S ∧ b ∈ S := h
      refine ⟨he'.1,?_⟩
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact he'.2.1
      · exact he'.2.2
  by_cases hm : l+X.card ≤ M.card
  · exact Or.inr ⟨M,⟨fun e he ↦ (hS e he).1,hM.1.2⟩,hm,fun e he ↦ (hS e he).2⟩
  · obtain ⟨O,_⟩ := MatchingOrientation.exists_prioritized M (fun _ ↦ True)
    let C := X ∪ matchedVertices M O
    have hCI : C ⊆ I := by
      intro a ha
      rcases Finset.mem_union.mp ha with hx | hx
      · exact hX hx
      · obtain ⟨e,he,hxa⟩ := (mem_matchedVertices_iff M O a).mp hx
        exact (Finset.mem_sdiff.mp ((hS e he).2 a hxa)).1
    have hcard := Finset.card_union_le X (matchedVertices M O)
    rw [matchedVertices_card O hM.1] at hcard
    change C.card ≤ _ at hcard
    refine Or.inl ⟨C,hCI,by omega,?_⟩
    intro a ha b hb he
    have hclass (x : V) (hx : x ∈ I \ C) : x ∈ S ∧ FreeOf M x := by
      have ho := (Finset.mem_sdiff.mp hx).2
      exact ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
        fun h ↦ ho (Finset.mem_union_left _ h)⟩,
        free_if_not_matched O (fun h ↦ ho (Finset.mem_union_right _ h))⟩
    exact free_not_selected K M hM (hclass a ha).2 (hclass b hb).2
      (show K.Adj a b from ⟨he,(hclass a ha).1,(hclass b hb).1⟩)

#print axioms sum_local_degree_eq_twice
#print axioms high_missing_set_bound
#print axioms finite_cover_or_matching
end StrongCliqueWeighted
