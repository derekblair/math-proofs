import HeavyEvenPathLift
import MatchingCycleGlue
import CoupledEdgeBudget

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W]

theorem walk_support_adj_chain (G : SimpleGraph W) {a b : W} (p : G.Walk a b) :
    p.support.IsChain G.Adj := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.support_cons, ← p.cons_tail_support]
    exact List.isChain_cons_cons.mpr ⟨h, by simpa only [p.cons_tail_support] using ih⟩

/-- A vertex outside the heavy roots, their mates, and the free set must miss at
least one heavy mate. Otherwise a short even path inside the core closes. -/
theorem light_port_misses_heavy_mate (G H : SimpleGraph W)
    [DecidableRel H.Adj] (hHG : H ≤ G) (hstrong : StrongSelection G H)
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M) (O : MatchingOrientation M)
    (A : Finset {e // e ∈ M}) (Z : Finset W) (hZ : ∀ z ∈ Z, FreeOf M z)
    (k : ℕ) (hk : 3 ≤ k) (hcard : 2*k-4 < A.card)
    (hheavy : ∀ i ∈ A, 2*k-2 ≤ (Z.filter (H.Adj (O.root i))).card)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (v : W) (hvI : v ∉ A.image O.root) (hvJ : v ∉ A.image O.partner)
    (hvZ : v ∉ Z) :
    ((A.image O.partner).filter (H.Adj v)).card < A.card := by
  classical
  let I := A.image O.root
  let J := A.image O.partner
  have hI : I.card = A.card := Finset.card_image_of_injective _ (O.root_injective hM.1)
  have hJ : J.card = A.card := Finset.card_image_of_injective _ (O.partner_injective hM.1)
  have root_Z (i : {e // e ∈ M}) : O.root i ∉ Z :=
    fun h ↦ hZ _ h i.val i.property (O.root_mem i)
  have mate_Z (i : {e // e ∈ M}) : O.partner i ∉ Z :=
    fun h ↦ hZ _ h i.val i.property (O.partner_mem i)
  have mate_I (i : {e // e ∈ M}) : O.partner i ∉ I := by
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    exact O.root_ne_any_partner hM.1 j i hj
  obtain ⟨a,ha,b,hb,hab,p,hp,hpL,hpV⟩ :=
    ambient_heavy_even_path G H hHG hstrong I Z k hk
      (by intro u hu; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu; exact root_Z i)
      (by intro u hu; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu; exact hheavy i hi)
      hno (2*k-4) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  have hiJ : O.partner i ∈ J := Finset.mem_image.mpr ⟨i,hi,rfl⟩
  have hjJ : O.partner j ∈ J := Finset.mem_image.mpr ⟨j,hj,rfl⟩
  by_contra hh
  have hc : J.card ≤ (J.filter (H.Adj v)).card := by
    change ¬ (J.filter (H.Adj v)).card < A.card at hh
    omega
  have he : J.filter (H.Adj v) = J :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hc
  have hvi := hHG ((Finset.mem_filter.mp (he.symm ▸ hiJ)).2)
  have hvj := hHG ((Finset.mem_filter.mp (he.symm ▸ hjJ)).2)
  have hmi : G.Adj (O.root i) (O.partner i) := hHG (hM.1.1 _ (O.edge_eq i ▸ i.property))
  have hmj : G.Adj (O.root j) (O.partner j) := hHG (hM.1.1 _ (O.edge_eq j ▸ j.property))
  have hpS := p.cons_tail_support
  have hpC := walk_support_adj_chain G p
  have hpN : p.support.Nodup := by rw [← SimpleGraph.Walk.isPath_def]; exact hp
  have hpE : p.support.getLast? = some (O.root j) := by
    rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
  have hpL' : p.support.tail.length = 2*k-4 := by
    have h := p.length_support
    rw [← hpS] at h
    simp only [List.length_cons] at h
    omega
  rw [← hpS] at hpC hpN hpE
  let R := [O.partner j, v, O.partner i]
  have hRC : (O.root j :: (R ++ [O.root i])).IsChain G.Adj := by
    simpa [R, List.isChain_cons_cons] using
      (show G.Adj (O.root j) (O.partner j) ∧ G.Adj (O.partner j) v ∧
        G.Adj v (O.partner i) ∧ G.Adj (O.partner i) (O.root i) from
        ⟨hmj,hvj.symm,hvi,hmi.symm⟩)
  have hRN : R.Nodup := by
    have hji : O.partner j ≠ O.partner i := fun h ↦
      hab (congrArg O.root ((O.partner_injective hM.1 h).symm))
    have hjv : O.partner j ≠ v := fun h ↦ hvJ (h ▸ hjJ)
    have hiv : v ≠ O.partner i := fun h ↦ hvJ (h.symm ▸ hiJ)
    simp [R, hji, hjv, hiv]
  have hd : ∀ x ∈ R, x ∉ O.root i :: p.support.tail := by
    intro x hx hxP
    rw [hpS] at hxP
    have hw := hpV x hxP
    simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h|h|h
    · subst x; exact hw.elim (mate_I j) (mate_Z j)
    · subst x; exact hw.elim hvI hvZ
    · subst x; exact hw.elim (mate_I i) (mate_Z i)
  obtain ⟨c,hc,hcL⟩ := PairPaths.cycle_of_return G (O.root i) (O.root j)
    p.support.tail R hpC hpN hpE hRC hRN hd (by simp [R])
  exact hno ⟨_, c, hc, by simp only [R,List.length_cons,List.length_nil] at hcL; omega⟩

#print axioms light_port_misses_heavy_mate
end StrongCliqueWeighted
