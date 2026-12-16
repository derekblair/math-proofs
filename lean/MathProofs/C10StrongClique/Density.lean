import MathProofs.C10StrongClique.Fan
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Order.Preorder.Finite

/-! A local form of the Hamiltonian degree-sum argument. In an edge-maximal
ten-cycle-free graph, adding a missing edge gives a path on ten vertices
in the old graph. Reversing a segment gives nine incompatible pairs of
possible neighbors of its ends. -/

namespace C10Profile
open Finset SimpleGraph

variable {V W : Type} {G : SimpleGraph V}

theorem Free.pull (free : Free G) (K : SimpleGraph W) (c : W ↪ V)
    (sub : ∀ x y, K.Adj x y → G.Adj (c x) (c y)) : Free K := by
  intro cyc
  obtain ⟨⟨f,h⟩,inj⟩ := (cycleGraph_isContained_iff (by decide : 2 < 10)).mpr cyc
  exact free ((cycleGraph_isContained_iff (by decide : 2 < 10)).mp
    ⟨⟨c ∘ f,fun e => sub _ _ (h e)⟩,c.injective.comp inj⟩)

namespace Density

def flip (i : Fin 9) (j : Fin 10) : Fin 10 :=
  if j.val ≤ i.val then j else (⟨(9 + i.val - j.val + 1)%10, Nat.mod_lt _ (by decide)⟩)

private theorem flip_inj : ∀ i a b, flip i a = flip i b → a = b := by decide +kernel

private theorem flip_adj : ∀ i j,
    (∃ a : Fin 9, flip i j = a.castSucc ∧ flip i (j+1) = a.succ) ∨
    (∃ a : Fin 9, flip i j = a.succ ∧ flip i (j+1) = a.castSucc) ∨
    (flip i j = i.castSucc ∧ flip i (j+1) = 9) ∨
    (flip i j = i.succ ∧ flip i (j+1) = 0) := by decide +kernel

private theorem rotate : ∀ (j : Fin 10) (i : Fin 9),
    i.castSucc + (j+1) ≠ j ∧ i.succ + (j+1) = (i.castSucc + (j+1))+1 ∧
    i.succ + (j+1) ≠ j+1 := by decide +kernel

variable [Fintype V]

omit [Fintype V] in
private theorem added {K : SimpleGraph V} (safe : Free K) {x y : V}
    (cyc : ¬ Free (K ⊔ edge x y)) :
    ∃ v : Fin 10 ↪ V, ((v 9 = x ∧ v 0 = y) ∨ (v 9 = y ∧ v 0 = x)) ∧
      ∀ i : Fin 9, K.Adj (v i.castSucc) (v i.succ) := by
  classical
  let J := K ⊔ edge x y
  unfold Free at cyc
  obtain ⟨⟨f,hf⟩,inj⟩ := (cycleGraph_isContained_iff (by decide : 2 < 10)).mpr
    (not_not.mp cyc)
  have steps (i : Fin 10) : J.Adj (f i) (f (i+1)) := hf
    ((cycleGraph_adj).mpr (.inr (by simp)))
  obtain ⟨j,miss⟩ : ∃ i, ¬ K.Adj (f i) (f (i+1)) := by
    by_contra! all; exact Fan.ring safe f inj all
  let v : Fin 10 ↪ V := ⟨fun i => f (i+(j+1)),fun _ _ e => add_right_cancel (inj e)⟩
  refine ⟨v,?_,?_⟩
  · have eu := (show K.Adj (f j) (f (j+1)) ∨ _ from steps j).resolve_left miss
    have eq : v 9 = f j := congrArg f ((show ∀ t : Fin 10, 9+(t+1) = t by decide) j)
    have eq' : v 0 = f (j+1) := congrArg f (zero_add _)
    rw [eq,eq']
    exact ((edge_adj _ _ _ _).mp eu).1
  intro i
  obtain ⟨a,b,d⟩ := rotate j i
  change K.Adj (f _) (f (i.succ + (j+1)))
  rw [b]
  let r := i.castSucc + (j+1)
  rcases (show K.Adj (f r) (f (r+1)) ∨ _ from steps r) with e|e
  · exact e
  have e' := (show K.Adj (f j) (f (j+1)) ∨ _ from steps j).resolve_left miss
  have neq : r ≠ j := a
  have rev : ¬ (r = j+1 ∧ r+1 = j) :=
    (show ∀ r j : Fin 10, ¬ (r = j+1 ∧ r+1 = j) by decide) _ _
  have ex := (edge_adj _ _ _ _).mp e
  have ey := (edge_adj _ _ _ _).mp e'
  have inj' (u w) (eq : f u = f w) : u = w := inj eq
  grind

variable [DecidableRel G.Adj]

private theorem ends (h : Free G) (v : Fin 10 ↪ V)
    (step : ∀ i : Fin 9, G.Adj (v i.castSucc) (v i.succ)) :
    G.degree (v 9) + G.degree (v 0) ≤ 9 + 2*(Fintype.card V-10) := by
  classical
  let A := univ.filter fun i : Fin 9 => G.Adj (v 9) (v i.castSucc)
  let B := univ.filter fun i : Fin 9 => G.Adj (v 0) (v i.succ)
  have disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have s := (mem_filter.mp hi).2
    have t := (mem_filter.mp hj).2
    apply Fan.ring h (v ∘ flip i) (v.injective.comp (fun a b => flip_inj i a b))
    intro j
    simp only [Function.comp_apply]
    rcases flip_adj i j with ⟨a,l,r⟩|⟨a,l,r⟩|⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
    · exact step a
    · exact (step a).symm
    · exact s.symm
    · exact t.symm
  have ab := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint disj,Fintype.card_fin] at ab
  let O := (univ : Finset V) \ univ.map v
  have oc : O.card = Fintype.card V - 10 := by
    unfold O
    rw [card_sdiff_of_subset (subset_univ _),card_map,card_univ,
      card_univ,Fintype.card_fin]
  have bound (i : Fin 10) (f : Fin 9 → Fin 10) (S : Finset (Fin 9))
      (cover : ∀ j, j ≠ i → ∃ a, f a = j) (hit : ∀ j, G.Adj (v i) (v (f j)) → j ∈ S) :
      G.degree (v i) ≤ S.card + O.card := by
    have incl : G.neighborFinset (v i) ⊆ (S.image (v ∘ f)) ∪ O := by
      intro x hx
      have e := (G.mem_neighborFinset _ _).mp hx
      by_cases m : x ∈ univ.map v
      · obtain ⟨j,_,rfl⟩ := mem_map.mp m
        obtain ⟨a,rfl⟩ := cover j (fun eq => e.ne (congrArg v eq.symm))
        exact mem_union_left _ (mem_image.mpr ⟨a,hit a e,rfl⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,m⟩)
    rw [← card_neighborFinset_eq_degree]
    exact (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
  have l := bound 9 Fin.castSucc A (by decide) (fun j e => mem_filter.mpr ⟨mem_univ _,e⟩)
  have r := bound 0 Fin.succ B (by decide) (fun j e => mem_filter.mpr ⟨mem_univ _,e⟩)
  omega

omit [DecidableRel G.Adj] in
theorem closure (h : Free G) :
    ∃ (K : SimpleGraph V) (_ : DecidableRel K.Adj), G ≤ K ∧ Free K ∧
      ∀ x y : V, x ≠ y → ¬ K.Adj x y → K.degree x + K.degree y ≤ 9 + 2*(Fintype.card V-10) := by
  classical
  let S := {K | G ≤ K ∧ Free K}
  obtain ⟨K,⟨sub,safe⟩,maximal⟩ := (Set.toFinite S).exists_maximal ⟨G,le_rfl,h⟩
  refine ⟨K,inferInstance,sub,safe,?_⟩
  intro x y ne gap
  have more : K ≤ K ⊔ edge x y := le_sup_left
  have cyc : ¬ Free (K ⊔ edge x y) := by
    intro bad
    apply gap
    apply maximal (show K ⊔ edge x y ∈ S from ⟨sub.trans more,bad⟩) more
    exact Or.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,ne⟩)
  obtain ⟨v,hv,step⟩ := added safe cyc
  have b := ends safe v step
  rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem low_pair (h : Free G) (n : 10 ≤ Fintype.card V) :
    ∃ x y : V, x ≠ y ∧ G.degree x + G.degree y ≤ 9 + 2*(Fintype.card V-10) := by
  obtain ⟨K,_,sub,safe,b⟩ := closure h
  obtain ⟨z⟩ : Nonempty (Fin 10 ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by simpa using n)
  obtain ⟨t,gap⟩ : ∃ t, ¬ K.Adj (z t) (z (t+1)) := by
    by_contra! all; exact Fan.ring safe _ z.injective all
  have ne : z t ≠ z (t+1) := fun e =>
    (show ∀ i : Fin 10, i ≠ i+1 by decide) t (z.injective e)
  exact ⟨_,_,ne,(Nat.add_le_add (G.degree_le_of_le sub)
    (G.degree_le_of_le sub)).trans (b _ _ ne gap)⟩

theorem delete_pair (h : Free G) {x y : V} (ne : x ≠ y) (n : 2 ≤ Fintype.card V) :
    ∃ (W : Type) (_ : Fintype W) (J : SimpleGraph W) (_ : DecidableRel J.Adj),
      Free J ∧ Fintype.card W + 2 = Fintype.card V ∧
        G.edgeFinset.card ≤ J.edgeFinset.card + (G.degree x + G.degree y) := by
  classical
  let U := ({x}ᶜ : Set V)
  let K := G.induce U
  let a : U := ⟨y,ne.symm⟩
  let D := ({a}ᶜ : Set U)
  let J := K.induce D
  have safe := h.pull K (Function.Embedding.subtype _) (fun _ _ e => e)
  have k : K.edgeFinset.card = G.edgeFinset.card - G.degree x :=
    (card_edgeFinset_induce_compl_singleton G x).trans (card_edgeFinset_deleteIncidenceSet G x)
  have j : J.edgeFinset.card = K.edgeFinset.card - K.degree a :=
    (card_edgeFinset_induce_compl_singleton K a).trans (card_edgeFinset_deleteIncidenceSet K a)
  have l : K.degree a ≤ G.degree y := by
    have inc : (K.neighborFinset a).image Subtype.val ⊆ G.neighborFinset y := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      exact (G.mem_neighborFinset _ _).mpr ((K.mem_neighborFinset _ _).mp hu)
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,
      ← card_image_of_injective _ (Subtype.val_injective (p := U))]
    exact card_le_card inc
  refine ⟨D,inferInstance,J,inferInstance,
    safe.pull J (Function.Embedding.subtype _) (fun _ _ e => e),?_,by omega⟩
  change Fintype.card (↥({a}ᶜ : Set U)) + 2 = _
  rw [Fintype.card_compl_set,@Fintype.card_unique (↥({a} : Set U))]
  change Fintype.card (↥({x}ᶜ : Set V)) - 1 + 2 = _
  rw [Fintype.card_compl_set,@Fintype.card_unique (↥({x} : Set V))]
  omega

theorem remove_two (h : Free G) (n : 10 ≤ Fintype.card V) :
    ∃ (W : Type) (_ : Fintype W) (J : SimpleGraph W) (_ : DecidableRel J.Adj),
      Free J ∧ Fintype.card W + 2 = Fintype.card V ∧
        G.edgeFinset.card ≤ J.edgeFinset.card + (9 + 2*(Fintype.card V-10)) := by
  obtain ⟨x,y,ne,b⟩ := low_pair h n
  obtain ⟨W,_,J,_,f,c,e⟩ := delete_pair h ne (by omega)
  exact ⟨W,inferInstance,J,inferInstance,f,c,by omega⟩

theorem ten (h : Free G) (n : Fintype.card V = 10) : G.edgeFinset.card ≤ 37 := by
  obtain ⟨W,_,J,_,_,m,e⟩ := remove_two h (by omega)
  have b := J.card_edgeFinset_le_card_choose_two
  rw [show Fintype.card W = 8 by omega,show Nat.choose 8 2 = 28 by decide] at b
  omega

theorem eleven (h : Free G) (n : Fintype.card V = 11) : G.edgeFinset.card ≤ 42 := by
  classical
  obtain ⟨x,y,_,b⟩ := low_pair h (by omega)
  obtain ⟨z,hz⟩ : ∃ z, G.degree z ≤ 5 := by
    by_cases a : G.degree x ≤ 5
    · exact ⟨x,a⟩
    · exact ⟨y,by omega⟩
  let K := G.induce {z}ᶜ
  have free := h.pull K (Function.Embedding.subtype _) (fun _ _ e => e)
  have t := ten free (by rw [Fintype.card_compl_set,@Fintype.card_unique (↥({z} : Set V))]; omega)
  have k : K.edgeFinset.card = G.edgeFinset.card - G.degree z :=
    (card_edgeFinset_induce_compl_singleton G z).trans (card_edgeFinset_deleteIncidenceSet G z)
  omega

theorem twelve (h : Free G) (n : Fintype.card V = 12) : G.edgeFinset.card ≤ 50 := by
  obtain ⟨W,_,J,_,f,m,e⟩ := remove_two h (by omega)
  have b := ten f (by omega)
  omega

theorem thirteen (h : Free G) (n : Fintype.card V = 13) : G.edgeFinset.card ≤ 57 := by
  obtain ⟨W,_,J,_,f,m,e⟩ := remove_two h (by omega)
  have b := eleven f (by omega)
  omega

end Density
end C10Profile
