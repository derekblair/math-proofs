import Mathlib

/-! A finite tree of diameter at most four has a vertex of radius at most two. -/
namespace Sumner.DiameterFour

open SimpleGraph

variable {V : Type*}

/-- In a tree at most one neighbor of a vertex decreases the distance
    to any fixed target. The uniqueness is of genuine shortest walks. -/
theorem unique_descending_neighbor {G : SimpleGraph V} (T : G.IsTree)
    (w c p q : V) (hp : G.Adj c p) (hq : G.Adj c q)
    (dp : G.dist w p + 1 = G.dist w c)
    (dq : G.dist w q + 1 = G.dist w c) :
    p = q := by
  have conn := ((SimpleGraph.isTree_iff G).mp T).1
  obtain ⟨P,hP⟩ := conn.exists_walk_length_eq_dist w p
  obtain ⟨Q,hQ⟩ := conn.exists_walk_length_eq_dist w q
  have pLen : (P.concat hp.symm).length = G.dist w c := by simpa [hP] using dp
  have qLen : (Q.concat hq.symm).length = G.dist w c := by simpa [hQ] using dq
  have pp := (P.concat hp.symm).isPath_of_length_eq_dist pLen
  have qp := (Q.concat hq.symm).isPath_of_length_eq_dist qLen
  obtain ⟨L,_,uniq⟩ := T.existsUnique_path w c
  have eq := (uniq (P.concat hp.symm) pp).trans (uniq (Q.concat hq.symm) qp).symm
  have pen := congrArg (fun v : G.Walk w c => v.penultimate) eq
  simpa only [SimpleGraph.Walk.penultimate_concat] using pen

private theorem branch_increases {G : SimpleGraph V} (T : G.IsTree)
    (w c p q : V) (hp : G.Adj c p) (hq : G.Adj c q) (neq : p ≠ q) :
    G.dist w p = G.dist w c + 1 ∨ G.dist w q = G.dist w c + 1 := by
  rcases T.dist_eq_dist_add_one_of_adj w hp with hp' | hp'
  · rcases T.dist_eq_dist_add_one_of_adj w hq with hq' | hq'
    · exact (neq (unique_descending_neighbor T w c p q hp hq hp'.symm hq'.symm)).elim
    · exact Or.inr hq'
  · exact Or.inl hp'

private theorem two_steps {G : SimpleGraph V} (T : G.IsTree)
    (w c p x : V) (hp : G.Adj c p) (hx : G.Adj p x) (neq : c ≠ x)
    (up : G.dist w p = G.dist w c + 1) :
    G.dist w x = G.dist w c + 2 := by
  rcases T.dist_eq_dist_add_one_of_adj w hx with down | up'
  · exact (neq (unique_descending_neighbor T w p c x hp.symm hx up.symm down.symm)).elim
  · omega

/-- An actual three-edge path gives a radius-two midpoint when
    the diameter is at most three. -/
theorem center_of_path3 {G : SimpleGraph V} (T : G.IsTree)
    (x c q y : V) (e₁ : G.Adj x c) (e₂ : G.Adj c q) (e₃ : G.Adj q y)
    (nd : [x,c,q,y].Nodup) (bound : ∀ u v, G.dist u v ≤ 3) :
    ∀ w, G.dist c w ≤ 2 := by
  intro w
  rw [SimpleGraph.dist_comm]
  have neq : x ≠ q := by simp at nd; tauto
  have last : c ≠ y := by simp at nd; tauto
  rcases branch_increases T w c x q e₁.symm e₂ neq with up | up
  · have hh := bound w x
    omega
  · have hh := two_steps T w c q y e₂ e₃ last up
    have hy := bound w y
    omega

/-- A genuine four-edge path provides its middle vertex for diameter
    at most four. -/
theorem center_of_path4 {G : SimpleGraph V} (T : G.IsTree)
    (x p c q y : V) (e₁ : G.Adj x p) (e₂ : G.Adj p c)
    (e₃ : G.Adj c q) (e₄ : G.Adj q y)
    (nd : [x,p,c,q,y].Nodup) (bound : ∀ u v, G.dist u v ≤ 4) :
    ∀ w, G.dist c w ≤ 2 := by
  intro w
  rw [SimpleGraph.dist_comm]
  have neq : p ≠ q := by simp at nd; tauto
  have fst : c ≠ x := by
    have h : x ≠ c := by simp at nd; tauto
    exact h.symm
  have last : c ≠ y := by simp at nd; tauto
  rcases branch_increases T w c p q e₂.symm e₃ neq with up | up
  · have hh := two_steps T w c p x e₂.symm e₁.symm fst up
    have hx := bound w x
    omega
  · have hh := two_steps T w c q y e₃ e₄ last up
    have hy := bound w y
    omega

private theorem walk_3_shape {G : SimpleGraph V} {x y : V} (p : G.Walk x y)
    (len : p.length = 3) (hp : p.IsPath) :
    ∃ c q, G.Adj x c ∧ G.Adj c q ∧ G.Adj q y ∧ [x,c,q,y].Nodup := by
  have nd := hp.support_nodup
  cases p with
  | nil => simp at len
  | cons e p =>
    cases p with
    | nil => simp at len
    | cons f p =>
      cases p with
      | nil => simp at len
      | cons g p =>
        cases p with
        | nil => exact ⟨_,_,e,f,g,nd⟩
        | cons h p => simp at len <;> omega

private theorem walk_4_shape {G : SimpleGraph V} {x y : V} (p : G.Walk x y)
    (len : p.length = 4) (hp : p.IsPath) :
    ∃ a c q, G.Adj x a ∧ G.Adj a c ∧ G.Adj c q ∧ G.Adj q y ∧
      [x,a,c,q,y].Nodup := by
  have nd := hp.support_nodup
  cases p with
  | nil => simp at len
  | cons e p =>
    cases p with
    | nil => simp at len
    | cons f p =>
      cases p with
      | nil => simp at len
      | cons g p =>
        cases p with
        | nil => simp at len
        | cons h p =>
          cases p with
          | nil => exact ⟨_,_,_,e,f,g,h,nd⟩
          | cons i p => simp at len <;> omega

/-- The pairwise distance form establishes a genuine center, without
    any choice of preexisting labels or supplied root. -/
theorem exists_radius_two_center_of_dist_le_four {G : SimpleGraph V} (T : G.IsTree)
    (bound : ∀ u v, G.dist u v ≤ 4) :
    ∃ c, ∀ w, G.dist c w ≤ 2 := by
  classical
  have conn := ((SimpleGraph.isTree_iff G).mp T).1
  by_cases four : ∃ x y, G.dist x y = 4
  · obtain ⟨x,y,he⟩ := four
    obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist x y
    obtain ⟨a,c,q,e₁,e₂,e₃,e₄,nd⟩ :=
      walk_4_shape p (hp.trans he) (p.isPath_of_length_eq_dist hp)
    exact ⟨c,center_of_path4 T x a c q y e₁ e₂ e₃ e₄ nd bound⟩
  · have three (u v : V) : G.dist u v ≤ 3 := by
      have hh := bound u v
      have ne : G.dist u v ≠ 4 := fun h => four ⟨u,v,h⟩
      omega
    by_cases face : ∃ x y, G.dist x y = 3
    · obtain ⟨x,y,he⟩ := face
      obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist x y
      obtain ⟨c,q,e₁,e₂,e₃,nd⟩ := walk_3_shape p (hp.trans he) (p.isPath_of_length_eq_dist hp)
      exact ⟨c,center_of_path3 T x c q y e₁ e₂ e₃ nd three⟩
    · obtain ⟨c⟩ := conn.nonempty
      refine ⟨c,?_⟩
      intro w
      have h := three c w
      have ne : G.dist c w ≠ 3 := fun h => face ⟨c,w,h⟩
      omega

/-- Finite diameter at most four implies an actual radius-two center. -/
theorem exists_radius_two_center_of_diam_le_four [Finite V] {G : SimpleGraph V}
    (T : G.IsTree) (bound : G.diam ≤ 4) :
    ∃ c, ∀ w, G.dist c w ≤ 2 := by
  have conn := ((SimpleGraph.isTree_iff G).mp T).1
  apply exists_radius_two_center_of_dist_le_four T
  intro u v
  letI : Nonempty V := conn.nonempty
  have hd : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp conn
  exact (SimpleGraph.dist_le_diam hd).trans bound

#print axioms Sumner.DiameterFour.unique_descending_neighbor
#print axioms Sumner.DiameterFour.center_of_path3
#print axioms Sumner.DiameterFour.center_of_path4
#print axioms Sumner.DiameterFour.exists_radius_two_center_of_dist_le_four
#print axioms Sumner.DiameterFour.exists_radius_two_center_of_diam_le_four

end Sumner.DiameterFour
