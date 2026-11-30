import MarkedEdgeCut
import LeafPeelKey

open scoped Sym2
namespace SumnerSignedRoster
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- The first neighbor on the unique simple path from a nonroot vertex:
equivalently, it is the neighbor whose side of the cut contains the root. -/
theorem neighbor_toward_vertex (tree : G.IsTree) {v c : V} (hne : v ≠ c) :
    ∃! w, G.Adj v w ∧ c ∈ edgeSide G v w w := by
  classical
  have witness (w : V) (adj : G.Adj v w) (side : c ∈ edgeSide G v w w) :
      ∃ p : G.Walk w c, p.IsPath ∧ v ∉ p.support := by
    obtain ⟨p⟩ := side
    let E : edgeCut G v w →g G := Hom.ofLE (fun _ _ h => h.1)
    let q := (p.toPath : (edgeCut G v w).Walk w c)
    let r := q.map E
    have hq : q.IsPath := p.toPath.property
    have hr : r.IsPath := Walk.map_isPath_of_injective (f := E) (fun _ _ h => h) hq
    refine ⟨r,hr,?_⟩
    intro hv
    have hw : v ∈ q.support := by simpa [r, Walk.support_map, E] using hv
    exact edgeCut_side_diff tree adj (show (edgeCut G v w).Reachable w v from ⟨q.takeUntil v hw⟩).symm
  obtain ⟨p,hp,uniq⟩ := tree.existsUnique_path v c
  have step : ∃ (w : V) (adj : G.Adj v w) (q : G.Walk w c), p = .cons adj q := by
    cases p with
    | nil => exact (hne rfl).elim
    | @cons a b d h q => exact ⟨b,h,q,rfl⟩
  obtain ⟨w,adj,q,rfl⟩ := step
  have hq := (Walk.cons_isPath_iff _ _).mp hp
  have reach : c ∈ edgeSide G v w w := by
    apply reachable_delete_edges_iff_exists_walk.mpr
    refine ⟨q,?_⟩
    intro he
    exact hq.2 (q.fst_mem_support_of_mem_edges he)
  refine ⟨w,⟨adj,reach⟩,?_⟩
  intro z hz
  obtain ⟨r,hr,hn⟩ := witness z hz.1 hz.2
  have eq := uniq (.cons hz.1 r) ((Walk.cons_isPath_iff _ _).mpr ⟨hr,hn⟩)
  have eqv := congrArg (fun a : G.Walk v c => a.getVert 1) eq
  have l : (Walk.cons hz.1 r).getVert 1 = z := (Walk.getVert_cons_succ (n := 0) r hz.1).trans r.getVert_zero
  have r' : (Walk.cons adj q).getVert 1 = w := (Walk.getVert_cons_succ (n := 0) q adj).trans q.getVert_zero
  exact l.symm.trans (eqv.trans r')

#print axioms neighbor_toward_vertex

open SumnerUnrooted

theorem peelUntil_preconnected (s : Finset V) (fuel : Nat)
    (h : (G.induce (↑s : Set V)).Preconnected) :
    (G.induce (↑(peelUntil G fuel s) : Set V)).Preconnected := by
  induction fuel generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [peelUntil]
    by_cases hl : s.card ≤ 2
    · rw [if_pos hl]; exact h
    · rw [if_neg hl]; exact ih (peel G s) (peel_preconnected G s h)

theorem peeledCenters_connected_small [Fintype V] (tree : G.IsTree) :
    (G.induce (↑(peeledCenters G) : Set V)).Preconnected ∧ (peeledCenters G).card ≤ 2 := by
  classical
  letI : Nonempty V := tree.isConnected.nonempty
  have con : (G.induce (↑(Finset.univ : Finset V) : Set V)).Preconnected := by
    rw [Finset.coe_univ]
    exact tree.isConnected.preconnected.induce_of_degree_eq_one (s := Set.univ)
      (fun p h => False.elim (h (Set.mem_univ _)))
  exact ⟨peelUntil_preconnected _ _ con,
    (peelUntil_exact G _ Finset.univ tree.IsAcyclic con Finset.univ_nonempty (by simp)).2⟩

theorem peeledCenters_adj [Fintype V] (tree : G.IsTree) {c d : V}
    (hc : c ∈ peeledCenters G) (hd : d ∈ peeledCenters G) (hcd : c ≠ d) :
    G.Adj c d := by
  classical
  obtain ⟨con,sz⟩ := peeledCenters_connected_small tree
  let S : Set V := peeledCenters G
  let a : S := ⟨c,hc⟩
  let b : S := ⟨d,hd⟩
  have hab : a ≠ b := fun h => hcd (congrArg Subtype.val h)
  obtain ⟨p⟩ := con a b
  have first {a b : S} (p : (G.induce S).Walk a b) (hne : a ≠ b) :
      ∃ u : S, (G.induce S).Adj a u := by
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ u _ ha _ => exact ⟨u,ha⟩
  obtain ⟨u,hu⟩ := first p hab
  have hn : c ≠ u.val := (show G.Adj c u.val from hu).ne
  have hsub : {c,u.val} ⊆ peeledCenters G := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hc
    · exact u.property
  have eq := Finset.eq_of_subset_of_card_le hsub (sz.trans (by simp [hn]))
  have hdu : d = u.val := (Finset.mem_insert.mp (eq.symm ▸ hd)).resolve_left hcd.symm |>
    Finset.mem_singleton.mp
  exact hdu.symm ▸ hu

/-- First step toward the invariant terminal center of the actual tree.
The cut condition handles both a center vertex and a center edge. -/
theorem neighbor_toward_peeledCenters [Fintype V] (tree : G.IsTree) {v : V}
    (hv : v ∉ peeledCenters G) :
    ∃! w, G.Adj v w ∧ ∀ c ∈ peeledCenters G, c ∈ edgeSide G v w w := by
  classical
  obtain ⟨c,hc⟩ := peeledCenters_nonempty tree
  have hvc : v ≠ c := fun h => hv (h.symm ▸ hc)
  obtain ⟨w,⟨adj,side⟩,uniq⟩ := neighbor_toward_vertex tree hvc
  refine ⟨w,⟨adj,?_⟩,?_⟩
  · intro d hd
    by_cases hcd : c = d
    · exact hcd ▸ side
    · have cd := peeledCenters_adj tree hc hd hcd
      have dodge : s(c,d) ≠ s(v,w) := by
        intro he
        rcases Sym2.eq_iff.mp he with ⟨h,_⟩ | ⟨_,h⟩
        · exact hvc h.symm
        · exact hv (h ▸ hd)
      have e : (edgeCut G v w).Adj c d := ⟨cd,fun he => dodge (Set.mem_singleton_iff.mp he.1)⟩
      exact side.trans e.reachable
  · intro u hu
    exact uniq u ⟨hu.1,hu.2 c hc⟩

#print axioms peeledCenters_adj
#print axioms neighbor_toward_peeledCenters

def Toward [Fintype V] (G : SimpleGraph V) (v w : V) : Prop :=
  G.Adj v w ∧ ∀ c ∈ peeledCenters G, c ∈ edgeSide G v w w

/-- Every noncentral undirected edge has exactly one direction toward the
center. A central edge has neither direction toward the whole center. -/
theorem edge_toward_or_central [Fintype V] (tree : G.IsTree) {x y : V} (a : G.Adj x y) :
    (x ∈ peeledCenters G ∧ y ∈ peeledCenters G) ∨
      (Toward G x y ∧ ¬ Toward G y x) ∨ (Toward G y x ∧ ¬ Toward G x y) := by
  classical
  by_cases center : x ∈ peeledCenters G ∧ y ∈ peeledCenters G
  · exact Or.inl center
  have common (c d : V) (hc : c ∈ peeledCenters G) (hd : d ∈ peeledCenters G) :
      (edgeCut G x y).Reachable c d := by
    by_cases hcd : c = d
    · subst d
      exact Reachable.refl _
    have hAdj := peeledCenters_adj tree hc hd hcd
    have dodge : s(c,d) ≠ s(x,y) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact center ⟨h₁ ▸ hc,h₂ ▸ hd⟩
      · exact center ⟨h₂ ▸ hd,h₁ ▸ hc⟩
    exact (show (edgeCut G x y).Adj c d from
      ⟨hAdj,fun he => dodge (Set.mem_singleton_iff.mp he.1)⟩).reachable
  obtain ⟨c,hc⟩ := peeledCenters_nonempty tree
  have notBoth (h : c ∈ edgeSide G x y x) (k : c ∈ edgeSide G x y y) :=
    Set.disjoint_left.mp (edgeCut_sides_disjoint tree a) h k
  rcases edgeCut_sides_cover tree x y c with left | right
  · refine Or.inr (Or.inr ⟨⟨a.symm,?_⟩,fun hr => notBoth left (hr.2 c hc)⟩)
    intro d hd
    simpa only [edgeSide, edgeCut_flip G y x] using left.trans (common c d hc hd)
  · refine Or.inr (Or.inl ⟨⟨a,?_⟩,fun hl => notBoth ?_ right⟩)
    · intro d hd
      exact right.trans (common c d hc hd)
    · simpa only [edgeSide, edgeCut_flip G y x] using hl.2 c hc

theorem toward_iso {W : Type*} {H : SimpleGraph W} [Fintype V] [Fintype W]
    (F : G ≃g H) (x y : V) : Toward G x y ↔ Toward H (F x) (F y) := by
  constructor
  · intro h
    refine ⟨F.map_rel_iff.mpr h.1,?_⟩
    intro c hc
    obtain ⟨p,rfl⟩ := F.surjective c
    exact (edgeSide_iso F x y y p).mp (h.2 p ((peeledCenters_iso F p).mpr hc))
  · intro h
    exact ⟨F.map_rel_iff.mp h.1,fun c hc =>
      (edgeSide_iso F x y y c).mpr (h.2 (F c) ((peeledCenters_iso F c).mp hc))⟩

#print axioms edge_toward_or_central
#print axioms toward_iso
end SumnerSignedRoster
