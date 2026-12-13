import Mathlib
namespace ChordalBG
abbrev V := Fin 5 ⊕ Fin 10
def pair : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def near : V → V → Prop
  | .inl a,.inl b => a=b
  | .inl a,.inr c => a=(pair c).1 ∨ a=(pair c).2
  | .inr c,.inl a => a=(pair c).1 ∨ a=(pair c).2
  | .inr _,.inr _ => True
instance : DecidableRel near := fun v w => by
  cases v <;> cases w <;> simp only [near] <;> infer_instance
theorem near_refl (v : V) : near v v := by cases v <;> simp [near]
theorem near_symm (v w : V) : near v w ↔ near w v := by
  cases v <;> cases w <;> simp [near,eq_comm]

def graph : SimpleGraph V where
  Adj v w := v≠w ∧ near v w
  symm := by
    constructor
    intro v w h
    exact ⟨Ne.symm h.1,(near_symm v w).mp h.2⟩
  loopless := by
    constructor
    intro v h
    exact h.1 rfl
theorem near_iff_closed (v w : V) : near v w ↔ v=w ∨ graph.Adj v w := by
  by_cases he : v=w
  · subst w
    simp [near_refl]
  · simp [graph,he]

def dominates2 (R : V → V → Prop) (u v : V) : Prop :=
  ∀ w, R u w ∨ R v w

def dominates3 (R : V → V → Prop) (u v z : V) : Prop :=
  ∀ w, R u w ∨ R v w ∨ R z w

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem no_pair : ∀ u v : V, ∃ w : V, ¬ near u w ∧ ¬ near v w := by decide
theorem triple_witness : dominates3 near (.inr 0) (.inr 7) (.inl 4) := by
  change ∀ w : V, near (.inr 0) w ∨ near (.inr 7) w ∨ near (.inl 4) w
  decide

theorem pair_except : ∀ (c : Fin 10) (x : Fin 5), ¬ near (.inr c) (.inl x) →
    ∃ d : Fin 10, ∀ w : V, w=.inl x ∨ near (.inr c) w ∨ near (.inr d) w := by decide

theorem color_patterns : ∀ f : Fin 5 → Fin 3, ∃ c : Fin 10,
    (∃ x : Fin 5, ∀ y : Fin 5, ¬ near (.inr c) (.inl y) → f y=f x) ∨
    (∀ tint : Fin 3, ∃ y : Fin 5, ¬ near (.inr c) (.inl y) ∧ f y=tint) := by decide

def completed (color : V → Fin 3) (v w : V) : Prop := near v w ∨ color v=color w
theorem every_three_clique_completion (color : V → Fin 3) :
    ∃ u v : V, dominates2 (completed color) u v := by
  let f : Fin 5 → Fin 3 := fun a => color (.inl a)
  obtain ⟨c,h⟩ := color_patterns f
  rcases h with ⟨x,hmono⟩ | hrain
  · refine ⟨.inr c,.inl x,?_⟩
    intro w
    cases w with
    | inr d => exact Or.inl (Or.inl trivial)
    | inl y =>
      by_cases hc : near (.inr c) (.inl y)
      · exact Or.inl (Or.inl hc)
      · exact Or.inr (Or.inr ((hmono y hc).symm))
  · obtain ⟨x,hx,hcolor⟩ := hrain (color (.inr c))
    obtain ⟨d,hd⟩ := pair_except c x hx
    refine ⟨.inr c,.inr d,?_⟩
    intro w
    rcases hd w with rfl | hc | hd'
    · exact Or.inl (Or.inr hcolor.symm)
    · exact Or.inl (Or.inl hc)
    · exact Or.inr (Or.inl hd')

theorem supergraph_lower_gamma (H : SimpleGraph V)
    (hG : ∀ v w, graph.Adj v w → H.Adj v w)
    (color : V → Fin 3)
    (hclique : ∀ v w, v≠w → color v=color w → H.Adj v w) :
    ∃ u v : V, ∀ w, (u=w ∨ H.Adj u w) ∨ (v=w ∨ H.Adj v w) := by
  have hsub (v w : V) (h : completed color v w) : v=w ∨ H.Adj v w := by
    by_cases he : v=w
    · exact Or.inl he
    · rcases h with h|h
      · exact Or.inr (hG _ _ ⟨he,h⟩)
      · exact Or.inr (hclique _ _ he h)
  obtain ⟨u,v,h⟩ := every_three_clique_completion color
  exact ⟨u,v,fun w => (h w).imp (hsub _ _) (hsub _ _)⟩

theorem split_independent (a b : Fin 5) (h : a≠b) :
    ¬ graph.Adj (.inl a) (.inl b) := by
  simp [graph,near,h]
theorem split_clique (a b : Fin 10) (h : a≠b) :
    graph.Adj (.inr a) (.inr b) := by simp [graph,near,h]
#print axioms no_pair
#print axioms triple_witness
#print axioms every_three_clique_completion
#print axioms supergraph_lower_gamma

theorem every_induced_has_simplicial (S : Finset V) (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, a≠b →
      graph.Adj v a → graph.Adj v b → graph.Adj a b := by
  classical
  by_cases h : ∃ x : Fin 5, Sum.inl x ∈ S
  · obtain ⟨x,hx⟩ := h
    refine ⟨.inl x,hx,?_⟩
    intro a _ b _ hab ha hb
    cases a with
    | inl y =>
      have hn : x=y := ha.2
      exact False.elim (ha.1 (congrArg Sum.inl hn))
    | inr c =>
      cases b with
      | inl y =>
        have hn : x=y := hb.2
        exact False.elim (hb.1 (congrArg Sum.inl hn))
      | inr d =>
        exact split_clique c d (fun h => hab (congrArg Sum.inr h))
  · obtain ⟨v,hv⟩ := hS
    refine ⟨v,hv,?_⟩
    intro a ha b hb hab _ _
    cases a with
    | inl x => exact False.elim (h ⟨x,ha⟩)
    | inr c =>
      cases b with
      | inl x => exact False.elim (h ⟨x,hb⟩)
      | inr d => exact split_clique c d (fun h => hab (congrArg Sum.inr h))

-- Every vertex in a chordless induced cycle of length at least four has two
-- nonadjacent neighbors inside the vertex set, impossible by this theorem.
theorem no_induced_chordless (S : Finset V) (hS : S.Nonempty)
    (hcycle : ∀ v∈S, ∃ a∈S, ∃ b∈S, a≠b ∧
      graph.Adj v a ∧ graph.Adj v b ∧ ¬ graph.Adj a b) : False := by
  obtain ⟨v,hv,hs⟩ := every_induced_has_simplicial S hS
  obtain ⟨a,ha,b,hb,hab,hva,hvb,hn⟩ := hcycle v hv
  exact hn (hs a ha b hb hab hva hvb)

theorem no_BG_clique_cover (H : SimpleGraph V)
    (hG : ∀ v w, graph.Adj v w → H.Adj v w)
    (cl : Fin 3 → Finset V)
    (hcover : ∀ v : V, ∃ i : Fin 3, v ∈ cl i)
    (hclique : ∀ i : Fin 3, ∀ v ∈ cl i, ∀ w ∈ cl i, v≠w → H.Adj v w) :
    ∃ u v : V, ∀ w, (u=w ∨ H.Adj u w) ∨ (v=w ∨ H.Adj v w) := by
  classical
  let color : V → Fin 3 := fun v => Classical.choose (hcover v)
  have hm (v : V) : v ∈ cl (color v) := Classical.choose_spec (hcover v)
  apply supergraph_lower_gamma H hG color
  intro v w hvw hc
  apply hclique (color v) v (hm v) w _ hvw
  rw [hc]
  exact hm w

#print axioms no_induced_chordless
#print axioms no_BG_clique_cover


def dominatingSet (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ w : V, ∃ v ∈ D, v=w ∨ G.Adj v w

theorem domination_number_three :
    (∃ D : Finset V, D.card=3 ∧ dominatingSet graph D) ∧
    (∀ D : Finset V, dominatingSet graph D → 3≤D.card) := by
  constructor
  · let D : Finset V := {Sum.inr 0,Sum.inr 7,Sum.inl 4}
    refine ⟨D,by decide,?_⟩
    intro w
    rcases triple_witness w with h|h|h
    · exact ⟨Sum.inr 0,by simp [D],(near_iff_closed _ _).mp h⟩
    · exact ⟨Sum.inr 7,by simp [D],(near_iff_closed _ _).mp h⟩
    · exact ⟨Sum.inl 4,by simp [D],(near_iff_closed _ _).mp h⟩
  · intro D hD
    by_contra hn
    have hh : D.card=0 ∨ D.card=1 ∨ D.card=2 := by omega
    rcases hh with h0|h1|h2
    · have he : D=∅ := Finset.card_eq_zero.mp h0
      obtain ⟨v,hv,_⟩ := hD (Sum.inl 0)
      rw [he] at hv
      exact Finset.notMem_empty _ hv
    · obtain ⟨v,he⟩ := Finset.card_eq_one.mp h1
      obtain ⟨w,hw,_⟩ := no_pair v v
      obtain ⟨z,hz,hcov⟩ := hD w
      rw [he] at hz
      have hzv : z=v := Finset.mem_singleton.mp hz
      subst z
      exact hw ((near_iff_closed _ _).mpr hcov)
    · obtain ⟨u,v,_,he⟩ := Finset.card_eq_two.mp h2
      obtain ⟨w,hu,hv⟩ := no_pair u v
      obtain ⟨z,hz,hcov⟩ := hD w
      rw [he] at hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact hu ((near_iff_closed _ _).mpr hcov)
      · exact hv ((near_iff_closed _ _).mpr hcov)

def BG_at_three (G : SimpleGraph V) : Prop :=
  ∃ H : SimpleGraph V, (∀ v w, G.Adj v w → H.Adj v w) ∧
    (∀ D : Finset V, dominatingSet H D → 3≤D.card) ∧
    ∃ cl : Fin 3 → Finset V, (∀ v : V, ∃ i : Fin 3, v∈cl i) ∧
      (∀ i : Fin 3, ∀ v∈cl i, ∀ w∈cl i, v≠w → H.Adj v w)

theorem counterexample_not_BG : ¬ BG_at_three graph := by
  intro h
  obtain ⟨H,hG,hgamma,cl,hcover,hcl⟩ := h
  obtain ⟨u,v,hdom⟩ := no_BG_clique_cover H hG cl hcover hcl
  have hd : dominatingSet H {u,v} := by
    intro w
    rcases hdom w with hu|hv
    · exact ⟨u,by simp,hu⟩
    · exact ⟨v,by simp,hv⟩
  have hl := hgamma {u,v} hd
  have hle : ({u,v} : Finset V).card≤2 := Finset.card_le_two
  omega

theorem complete_counterexample :
    (∀ S : Finset V, S.Nonempty → ∃ v∈S, ∀ a∈S, ∀ b∈S,
      a≠b → graph.Adj v a → graph.Adj v b → graph.Adj a b) ∧
    (∃ D : Finset V, D.card=3 ∧ dominatingSet graph D) ∧
    (∀ D : Finset V, dominatingSet graph D → 3≤D.card) ∧
    ¬ BG_at_three graph :=
  ⟨every_induced_has_simplicial,domination_number_three.1,domination_number_three.2,counterexample_not_BG⟩
#print axioms complete_counterexample

end ChordalBG
