import ReversalCounts
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

open scoped Sym2
namespace SumnerSignedRoster
open SumnerUnrooted SimpleGraph
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def edgeCut (G : SimpleGraph V) (x y : V) : SimpleGraph V :=
  G \ fromEdgeSet {s(x,y)}

def edgeSide (G : SimpleGraph V) (x y : V) (p : V) : Set V :=
  {v | (edgeCut G x y).Reachable p v}

theorem edgeCut_flip (G : SimpleGraph V) (x y : V) : edgeCut G x y = edgeCut G y x := by
  simp only [edgeCut, Sym2.eq_swap]

theorem edgeCut_side_diff (tree : G.IsTree) {x y : V} (adj : G.Adj x y) :
    ¬ (edgeCut G x y).Reachable x y :=
  (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.IsAcyclic adj)).2

private theorem edgeCut_walk_sides {x y v z : V} (p : G.Walk v z)
    (hz : z ∈ edgeSide G x y x) :
    v ∈ edgeSide G x y x ∨ v ∈ edgeSide G x y y := by
  classical
  induction p with
  | nil => exact Or.inl hz
  | @cons a b c hab p ih =>
    by_cases hc : (edgeCut G x y).Adj a b
    · rcases ih hz with hx | hy
      · exact Or.inl (hx.trans hc.symm.reachable)
      · exact Or.inr (hy.trans hc.symm.reachable)
    · have he : s(a,b) = s(x,y) := by
        by_contra hn
        exact hc ⟨hab,fun hh => hn (Set.mem_singleton_iff.mp hh.1)⟩
      rcases Sym2.eq_iff.mp he with ⟨h,_⟩ | ⟨h,_⟩
      · exact Or.inl (h.symm ▸ Reachable.refl x)
      · exact Or.inr (h.symm ▸ Reachable.refl y)

theorem edgeCut_sides_cover (tree : G.IsTree) (x y v : V) :
    v ∈ edgeSide G x y x ∨ v ∈ edgeSide G x y y := by
  obtain ⟨p⟩ := tree.isConnected.preconnected v x
  exact edgeCut_walk_sides p (Reachable.refl _)

theorem edgeCut_sides_disjoint (tree : G.IsTree) {x y : V} (hxy : G.Adj x y) :
    Disjoint (edgeSide G x y x) (edgeSide G x y y) :=
  Set.disjoint_left.mpr (fun _ hl hr => edgeCut_side_diff tree hxy (hl.trans hr.symm))

noncomputable def edgeSplitEquiv (tree : G.IsTree) {x y : V} (hxy : G.Adj x y) :
    V ≃ (edgeSide G x y x) ⊕ (edgeSide G x y y) := by
  classical
  let toFun (v : V) : (edgeSide G x y x) ⊕ (edgeSide G x y y) :=
    if hl : v ∈ edgeSide G x y x then .inl ⟨v,hl⟩
    else .inr ⟨v,(edgeCut_sides_cover tree x y v).resolve_left hl⟩
  let invFun : (edgeSide G x y x) ⊕ (edgeSide G x y y) → V := Sum.elim Subtype.val Subtype.val
  refine ⟨toFun,invFun,?_,?_⟩
  · intro v
    by_cases hl : v ∈ edgeSide G x y x <;> simp [toFun,invFun,hl]
  · rintro (v | v)
    · simp [toFun,invFun,v.property]
    · have hv : v.val ∉ edgeSide G x y x :=
        fun h => Set.disjoint_left.mp (edgeCut_sides_disjoint tree hxy) h v.property
      simp [toFun,invFun,hv]

theorem edgeSide_tree (tree : G.IsTree) (x y p : V) :
    (G.induce (edgeSide G x y p)).IsTree := by
  let C := (edgeCut G x y).connectedComponentMk p
  have eq : C.supp = edgeSide G x y p := by
    ext v
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.trans ⟨Reachable.symm, Reachable.symm⟩)
  have hC : ((edgeCut G x y).induce C.supp).Connected := C.connected_toSimpleGraph
  rw [eq] at hC
  have hm : (edgeCut G x y).induce (edgeSide G x y p) ≤ G.induce (edgeSide G x y p) :=
    fun a b e => e.1
  exact ⟨hC.mono hm, tree.IsAcyclic.induce _⟩

theorem edgeSplit_order [Finite V] (tree : G.IsTree) {x y : V} (hxy : G.Adj x y) :
    Nat.card V = Nat.card (edgeSide G x y x) + Nat.card (edgeSide G x y y) := by
  rw [← Nat.card_sum]
  exact Nat.card_congr (edgeSplitEquiv tree hxy)

theorem edgeCut_adj_cross (tree : G.IsTree) {x y : V} (hxy : G.Adj x y)
    {u v : V} (hu : u ∈ edgeSide G x y x) (hv : v ∈ edgeSide G x y y)
    (adj : G.Adj u v) : u = x ∧ v = y := by
  have hCut : ¬ (edgeCut G x y).Adj u v :=
    fun k => edgeCut_side_diff tree hxy (hu.trans (k.reachable.trans hv.symm))
  have he : s(u,v) = s(x,y) := by
    classical
    by_contra hn
    exact hCut ⟨adj, fun hh => hn (Set.mem_singleton_iff.mp hh.1)⟩
  rcases Sym2.eq_iff.mp he with hh | ⟨rfl,rfl⟩
  · exact hh
  · exact False.elim (edgeCut_side_diff tree hxy hu)

def edgeCutIso (F : G ≃g H) (x y : V) :
    edgeCut G x y ≃g edgeCut H (F x) (F y) where
  toEquiv := F.toEquiv
  map_rel_iff' := by
    intro a b
    change (H.Adj (F a) (F b) ∧ ¬ (s(F a,F b) ∈ {s(F x,F y)} ∧ F a ≠ F b)) ↔
      (G.Adj a b ∧ ¬ (s(a,b) ∈ {s(x,y)} ∧ a ≠ b))
    rw [F.map_rel_iff]
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, ne_eq, F.injective.eq_iff]

theorem edgeSide_iso (F : G ≃g H) (x y p v : V) :
    v ∈ edgeSide G x y p ↔ F v ∈ edgeSide H (F x) (F y) (F p) := by
  let E := edgeCutIso F x y
  constructor
  · intro h
    exact h.map E.toHom
  · intro h
    change (edgeCut H (F x) (F y)).Reachable (E p) (E v) at h
    have hw := h.map E.symm.toHom
    change (edgeCut G x y).Reachable (E.symm (E p)) (E.symm (E v)) at hw
    simpa only [RelIso.symm_apply_apply] using hw

def edgeSideOrientation (T : OrientedTree V) (x y p : V) :
    OrientedTree (edgeSide T.graph x y p) where
  graph := T.graph.induce _
  tree := edgeSide_tree T.tree x y p
  arcs u v := T.arcs u.val v.val
  sound h := T.sound h
  cover h := T.cover h
  antisym h := T.antisym h

/-- On a reversed fixed edge the original tail and head must be exchanged. -/
theorem reversed_arc_swap (T : OrientedTree V) {x y : V} (hxy : T.arcs x y)
    (e : DirIso T.arcs (Reverse T.arcs))
    (fixed : s(e.e x,e.e y) = s(x,y)) : e.e x = y ∧ e.e y = x := by
  rcases Sym2.eq_iff.mp fixed with ⟨hx,hy⟩ | h
  · exact False.elim (no_reversal_fixed_dart T (T.sound hxy) e hx hy)
  · exact h

/-- The two rooted sides of an edge preserved by global reversal are
conjugate. The map is induced by the actual reversing isomorphism. -/
noncomputable def fixedEdge_conjugate (T : OrientedTree V) {x y : V} (hxy : T.arcs x y)
    (e : DirIso T.arcs (Reverse T.arcs)) (fixed : s(e.e x,e.e y) = s(x,y)) :
    {f : DirIso (edgeSideOrientation T x y x).arcs (Reverse (edgeSideOrientation T x y y).arcs) //
      f.e ⟨x,Reachable.refl x⟩ = ⟨y,Reachable.refl y⟩} := by
  let F := e.graphIso (T := T) (U := T.reverse)
  have ⟨hx,hy⟩ := reversed_arc_swap T hxy e fixed
  have hxF : F x = y := hx
  have hyF : F y = x := hy
  have hs (v : V) : v ∈ edgeSide T.graph x y x ↔ e.e v ∈ edgeSide T.graph x y y := by
    have hh := edgeSide_iso F x y x v
    change v ∈ edgeSide T.graph x y x ↔ F v ∈ edgeSide T.graph (F x) (F y) (F x) at hh
    rw [hxF,hyF] at hh
    simpa only [edgeSide, edgeCut_flip T.graph y x] using hh
  let f := e.e.subtypeEquiv (fun v => hs v)
  exact ⟨⟨f,fun u v => e.arc_iff u.val v.val⟩, Subtype.ext hx⟩

private theorem edgeSplitEquiv_val {x y : V} (tree : G.IsTree) (hxy : G.Adj x y)
    (v : edgeSide G x y x ⊕ edgeSide G x y y) :
    (edgeSplitEquiv tree hxy).symm v = Sum.elim Subtype.val Subtype.val v := rfl

/-- Conversely, any genuine rooted conjugacy of the sides glues with its
inverse to a global reversal preserving the marked, unordered edge. -/
noncomputable def conjugate_fixedEdge (T : OrientedTree V) {x y : V} (hxy : T.arcs x y)
    (f : DirIso (edgeSideOrientation T x y x).arcs (Reverse (edgeSideOrientation T x y y).arcs))
    (hroot : f.e ⟨x,Reachable.refl x⟩ = ⟨y,Reachable.refl y⟩) :
    {e : DirIso T.arcs (Reverse T.arcs) // e.e x = y ∧ e.e y = x} := by
  let S := edgeSplitEquiv T.tree (T.sound hxy)
  let M : (edgeSide T.graph x y x ⊕ edgeSide T.graph x y y) ≃
      (edgeSide T.graph x y x ⊕ edgeSide T.graph x y y) :=
    (Equiv.sumCongr f.e f.e.symm).trans (Equiv.sumComm _ _)
  let E := S.trans (M.trans S.symm)
  have left (u : edgeSide T.graph x y x) : E u.val = (f.e u).val := by
    change E (S.symm (.inl u)) = _
    rw [show E (S.symm (.inl u)) = S.symm (M (.inl u)) by simp [E]]
    rfl
  have right (u : edgeSide T.graph x y y) : E u.val = (f.e.symm u).val := by
    change E (S.symm (.inr u)) = _
    rw [show E (S.symm (.inr u)) = S.symm (M (.inr u)) by simp [E]]
    rfl
  have ex : E x = y := (left ⟨x,Reachable.refl x⟩).trans (congrArg Subtype.val hroot)
  have ey : E y = x := (right ⟨y,Reachable.refl y⟩).trans
    (congrArg Subtype.val (f.e.symm_apply_eq.mpr hroot.symm))
  have forward (u v : V) (h : T.arcs u v) : T.arcs (E v) (E u) := by
    rcases edgeCut_sides_cover T.tree x y u with hu | hu <;>
      rcases edgeCut_sides_cover T.tree x y v with hv | hv
    · rw [left ⟨u,hu⟩, left ⟨v,hv⟩]
      exact (f.arc_iff ⟨u,hu⟩ ⟨v,hv⟩).mp h
    · obtain ⟨rfl,rfl⟩ := edgeCut_adj_cross T.tree (T.sound hxy) hu hv (T.sound h)
      simpa only [ex,ey] using hxy
    · obtain ⟨rfl,rfl⟩ := edgeCut_adj_cross T.tree (T.sound hxy) hv hu (T.sound h).symm
      exact False.elim (T.antisym hxy h)
    · rw [right ⟨u,hu⟩, right ⟨v,hv⟩]
      exact (f.reverse.symm.arc_iff ⟨u,hu⟩ ⟨v,hv⟩).mp h
  have invol (v : V) : E (E v) = v := by
    rcases edgeCut_sides_cover T.tree x y v with hv | hv
    · rw [left ⟨v,hv⟩, right (f.e ⟨v,hv⟩), Equiv.symm_apply_apply]
    · rw [right ⟨v,hv⟩, left (f.e.symm ⟨v,hv⟩), Equiv.apply_symm_apply]
  exact ⟨⟨E,fun u v => ⟨forward u v, fun h => by
    have hh := forward (E v) (E u) h
    rwa [invol,invol] at hh⟩⟩,ex,ey⟩

theorem fixedEdge_iff_conjugate (T : OrientedTree V) {x y : V} (hxy : T.arcs x y) :
    (∃ e : DirIso T.arcs (Reverse T.arcs), s(e.e x,e.e y) = s(x,y)) ↔
    (∃ f : DirIso (edgeSideOrientation T x y x).arcs (Reverse (edgeSideOrientation T x y y).arcs),
      f.e ⟨x,Reachable.refl x⟩ = ⟨y,Reachable.refl y⟩) := by
  constructor
  · rintro ⟨e,he⟩
    exact ⟨(fixedEdge_conjugate T hxy e he).val, (fixedEdge_conjugate T hxy e he).property⟩
  · rintro ⟨f,hf⟩
    obtain ⟨e,hx,hy⟩ := conjugate_fixedEdge T hxy f hf
    exact ⟨e, by rw [hx,hy,Sym2.eq_swap]⟩

theorem reversal_fixed_edge_has_half_size [Finite V] (T : OrientedTree V) {x y : V}
    (hxy : T.arcs x y) (e : DirIso T.arcs (Reverse T.arcs)) (he : s(e.e x,e.e y) = s(x,y)) :
    Nat.card V = 2 * Nat.card (edgeSide T.graph x y x) := by
  let F := (fixedEdge_conjugate T hxy e he).val.e
  have hh := Nat.card_congr F
  rw [edgeSplit_order T.tree (T.sound hxy), ← hh]
  omega

#print axioms edgeSplit_order
#print axioms edgeCut_adj_cross
#print axioms fixedEdge_iff_conjugate
#print axioms reversal_fixed_edge_has_half_size
end SumnerSignedRoster
