import Mathlib.Combinatorics.SimpleGraph.Acyclic

open scoped Sym2
namespace SumnerTree
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private def stayMap (e : Sym2 V) (S : Set V)
    (avoid : ∀ x y : S, s(x.val,y.val) ≠ e) :
    G.induce S →g (G \ fromEdgeSet {e}) where
  toFun := Subtype.val
  map_rel' := by
    intro x y h
    exact ⟨h, fun hd => avoid x y (Set.mem_singleton_iff.mp hd.1)⟩

theorem uniqueAttachment (core : Set V) (forest : G.IsAcyclic)
    (coreConn : (G.induce core).Preconnected)
    {u v : core} {x y : (coreᶜ : Set V)} (edge : G.Adj u.val x.val) (other : G.Adj v.val y.val)
    (same : (G.induce coreᶜ).Reachable x y) :
    u = v ∧ x = y := by
  classical
  by_contra hn
  have hb := (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp forest edge)).2
  let e := s(u.val,x.val)
  let H := G \ fromEdgeSet {e}
  have clipCore : ∀ a b : core, s(a.val,b.val) ≠ e := by
    intro a b eq
    rcases Sym2.eq_iff.mp eq with ⟨_,h⟩ | ⟨h,_⟩
    · exact x.property (h ▸ b.property)
    · exact x.property (h ▸ a.property)
  have clipOut : ∀ a b : (coreᶜ : Set V), s(a.val,b.val) ≠ e := by
    intro a b eq
    rcases Sym2.eq_iff.mp eq with ⟨h,_⟩ | ⟨_,h⟩
    · exact a.property (h.symm ▸ u.property)
    · exact b.property (h.symm ▸ u.property)
  have detour : H.Adj v.val y.val := by
    refine ⟨other,?_⟩
    intro hh
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hh.1) with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
    · exact hn ⟨Subtype.ext h₁.symm, Subtype.ext h₂.symm⟩
    · exact x.property (h₁ ▸ v.property)
  have first : H.Reachable u.val v.val := (coreConn u v).map (stayMap e core clipCore)
  have last : H.Reachable y.val x.val := same.symm.map (stayMap e coreᶜ clipOut)
  exact hb (first.trans (detour.reachable.trans last))

private theorem firstEntry (core : Set V) {x z : V} (w : G.Walk x z) (zIn : z ∈ core)
    (xOut : x ∉ core) :
    ∃ (y : (coreᶜ : Set V)) (u : core), (G.induce coreᶜ).Reachable ⟨x,xOut⟩ y ∧
      G.Adj u.val y.val := by
  classical
  induction w with
  | nil => exact (xOut zIn).elim
  | @cons a b c hab w ih =>
    by_cases h : b ∈ core
    · exact ⟨⟨a,xOut⟩,⟨b,h⟩,SimpleGraph.Reachable.refl _,hab.symm⟩
    · obtain ⟨y,u,hr,ha⟩ := ih zIn h
      have step : (G.induce coreᶜ).Adj ⟨a,xOut⟩ ⟨b,h⟩ := hab
      exact ⟨y,u,step.reachable.trans hr,ha⟩

/-- Every component of the induced complement has exactly one crossing edge to the core.
This holds without finiteness. The component is specified by any one of its vertices. -/
theorem uniqueComponentAttachment (core : Set V) (tree : G.IsTree)
    (coreConn : (G.induce core).Connected) (x : (coreᶜ : Set V)) :
    ∃! p : core × ↑(coreᶜ : Set V), (G.induce coreᶜ).Reachable x p.2 ∧ G.Adj p.1.val p.2.val := by
  classical
  obtain ⟨z⟩ := coreConn.nonempty
  obtain ⟨w⟩ := tree.isConnected.preconnected x.val z.val
  obtain ⟨y,u,hr,ha⟩ := firstEntry core w z.property x.property
  refine ⟨(u,y),⟨hr,ha⟩,?_⟩
  intro p hp
  obtain ⟨a,b⟩ := p
  have h := uniqueAttachment core tree.IsAcyclic coreConn.preconnected
     ha hp.2 (hr.symm.trans hp.1)
  exact Prod.ext h.1.symm h.2.symm

/-- Adjacency between two complement vertices forces them into the same complement component. -/
theorem noCrossComponentEdge (core : Set V) {x y : (coreᶜ : Set V)}
    (different : ¬ (G.induce coreᶜ).Reachable x y) : ¬ G.Adj x.val y.val := by
  intro adj
  exact different (show (G.induce coreᶜ).Adj x y from adj).reachable

theorem indexedAttachment (core : Set V) (tree : G.IsTree)
    (coreConn : (G.induce core).Connected)
    (C : (G.induce coreᶜ).ConnectedComponent) :
    ∃! p : core × ↑C.supp, G.Adj p.1.val p.2.val.val := by
  classical
  let out := (G.induce coreᶜ)
  obtain ⟨x,hx⟩ := C.nonempty_supp
  have hc : ∀ y, y ∈ C.supp ↔ out.Reachable x y := by
    intro y
    rw [ConnectedComponent.mem_supp_iff, ← (ConnectedComponent.mem_supp_iff C x).mp hx]
    exact ConnectedComponent.eq.trans ⟨Reachable.symm, Reachable.symm⟩
  obtain ⟨p,hp,hu⟩ := uniqueComponentAttachment core tree coreConn x
  refine ⟨(p.1,⟨p.2,(hc p.2).mpr hp.1⟩),hp.2,?_⟩
  intro q hq
  have e : (q.1,q.2.val) = p := hu _ ⟨(hc q.2.val).mp q.2.property,hq⟩
  exact Prod.ext (congrArg (fun a : core × ↑(coreᶜ : Set V) => a.1) e)
    (Subtype.ext (congrArg (fun a : core × ↑(coreᶜ : Set V) => a.2) e))

theorem indexedNoCross (core : Set V)
    {C D : (G.induce coreᶜ).ConnectedComponent} (h : C ≠ D)
    (x : C.supp) (y : D.supp) :
    ¬ G.Adj x.val.val y.val.val := by
  intro e
  apply h
  rw [← (ConnectedComponent.mem_supp_iff C x.val).mp x.property,
      ← (ConnectedComponent.mem_supp_iff D y.val).mp y.property]
  exact ConnectedComponent.eq.mpr (show (G.induce coreᶜ).Adj x.val y.val from e).reachable

noncomputable def outsideComponents (core : Set V) :
    (↑(coreᶜ : Set V)) ≃ (Σ C : (G.induce coreᶜ).ConnectedComponent, ↑C.supp) where
  toFun x := ⟨_,⟨x,rfl⟩⟩
  invFun x := x.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨C,x,h⟩
    change (G.induce coreᶜ).connectedComponentMk x = C at h
    subst C
    rfl

noncomputable def decomposeVertices (core : Set V) :
    V ≃ core ⊕ (Σ C : (G.induce coreᶜ).ConnectedComponent, ↑C.supp) := by
  classical
  exact (Equiv.sumCompl core).symm.trans (Equiv.sumCongr (Equiv.refl _) (outsideComponents core))

#print axioms decomposeVertices
#print axioms indexedAttachment
#print axioms indexedNoCross
#print axioms uniqueAttachment
#print axioms uniqueComponentAttachment
#print axioms noCrossComponentEdge
end SumnerTree
