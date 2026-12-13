import MathProofs.Sheehan.PortCut

/-! # Vertex deletion and a sufficient condition using four roots -/

namespace Sheehan

open Finset

/-- A finite graph is four-vertex-connected if it has at least five vertices
and deleting any set of at most three vertices leaves a connected graph. -/
def FourVertexConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  5 ≤ Fintype.card V ∧ ∀ D : Finset V, D.card ≤ 3 → (G.induce {x | x ∉ D}).Connected

namespace FourVertexConnected

variable {V : Type*} (G : SimpleGraph V)

/-- A walk specified by its internal vertices, with endpoints given separately. -/
def Via (x y : V) : List V → Prop
  | [] => G.Adj x y
  | z :: l => G.Adj x z ∧ Via z y l

private lemma survives (D : Finset V) (x y : V) (xs : List V)
    (hx : x ∉ D) (hy : y ∉ D) (h : Via G x y xs) (hs : ∀ z ∈ xs, z ∉ D) :
    (G.induce {v | v ∉ D}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction xs generalizing x with
  | nil => exact SimpleGraph.Adj.reachable h
  | cons z l ih =>
    have hz := hs z (by simp)
    have he : (G.induce {v | v ∉ D}).Adj ⟨x, hx⟩ ⟨z, hz⟩ := h.1
    exact he.reachable.trans (ih z hz h.2 (fun w hw => hs w (List.mem_cons_of_mem _ hw)))

private lemma spare (D : Finset V) (hd : D.card ≤ 3) (p : Fin 4 → List V)
    (disj : ∀ i j, i ≠ j → ∀ z ∈ p i, z ∉ p j) : ∃ i, ∀ z ∈ p i, z ∉ D := by
  by_contra! hn
  choose f hf hmem using hn
  let g (i : Fin 4) : D := ⟨f i, hmem i⟩
  have hinj : Function.Injective g := by
    intro i j he
    have hij : f i = f j := congrArg Subtype.val he
    by_contra hne
    exact disj i j hne (f i) (hf i) (hij.symm ▸ hf j)
  have hc := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_fin, Fintype.card_coe] at hc
  omega

/-- Four distinct roots suffice if each root can reach every other vertex
by four walks with pairwise disjoint interiors. -/
theorem of_routes [Fintype V] (hn : 5 ≤ Fintype.card V)
    (root : Fin 4 ↪ V) (path : Fin 4 → V → Fin 4 → List V)
    (valid : ∀ i y, root i ≠ y → ∀ j, Via G (root i) y (path i y j))
    (disj : ∀ i y a b, a ≠ b → ∀ z ∈ path i y a, z ∉ path i y b) :
    FourVertexConnected G := by
  classical
  refine ⟨hn, fun D hd => ?_⟩
  obtain ⟨i, hi⟩ := spare D hd (fun j => [root j]) (by
    intro a b hab z hz
    simp only [List.mem_singleton] at hz ⊢
    exact fun h => hab (root.injective (hz.symm.trans h)))
  have hx : root i ∉ D := hi _ (by simp)
  apply (G.induce {v | v ∉ D}).connected_iff_exists_forall_reachable.mpr
  refine ⟨⟨root i, hx⟩, fun ⟨y, hy⟩ => ?_⟩
  by_cases he : root i = y
  · subst y; exact .refl _
  obtain ⟨j, hj⟩ := spare D hd (path i y) (disj i y)
  exact survives G D _ _ _ hx hy (valid i y he j) hj

end FourVertexConnected
end Sheehan
