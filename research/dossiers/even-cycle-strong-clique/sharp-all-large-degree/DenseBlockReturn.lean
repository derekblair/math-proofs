import DenseBlockAmbientPath

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

/-- Returning through three vertices outside a certified path adds
exactly four edges, or three to the length of its vertex word. -/
theorem cycle_from_four_edge_return (G : SimpleGraph V) (U : Finset V)
    (p : List V) (hp : PathDensity.InSetPath G.Adj U p)
    (x y a v b : V) (hx : p.head? = some x) (hy : p.getLast? = some y)
    (ha : a ∉ U) (hv : v ∉ U) (hb : b ∉ U)
    (hav : a ≠ v) (hvb : v ≠ b) (hab : a ≠ b)
    (hxa : G.Adj x a) (hav' : G.Adj a v) (hvb' : G.Adj v b) (hby : G.Adj b y) :
    ∃ c : G.Walk x x, c.IsCycle ∧ c.length = p.length+3 := by
  have hstart : x::p.tail = p := List.cons_head?_tail (by rw [hx]; rfl)
  have hQ : (y::([b,v,a]++[x])).IsChain G.Adj := by
    simp [List.isChain_cons_cons,hby.symm,hvb'.symm,hav'.symm,hxa.symm]
  have hQN : ([b,v,a] : List V).Nodup := by simp [hvb.symm,hab.symm,hav.symm]
  have hDis : ∀ w ∈ ([b,v,a] : List V), w ∉ x::p.tail := by
    intro w hw hw'
    have hm := hp.2.2 w (hstart ▸ hw')
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hb hm
    · exact hv hm
    · exact ha hm
  obtain ⟨c,hc,hL⟩ := PairPaths.cycle_of_return G x y p.tail [b,v,a]
    (hstart.symm ▸ hp.2.1) (hstart.symm ▸ hp.1) (hstart.symm ▸ hy)
    hQ hQN hDis (by simp)
  have hl : p.tail.length + 1 = p.length := by
    rw [←List.length_cons (a := x), hstart]
  exact ⟨c,hc,by simp only [List.length_cons,List.length_nil] at hL; omega⟩

/-- If any two low roots have an exact ambient path, a light endpoint
can contact at most one low partner. The excluded high roots can cost at
most their own cardinality in the overall partner-contact bound. -/
theorem dense_light_port_contact_cap (G J : SimpleGraph V)
    [DecidableRel G.Adj] (hJG : J ≤ G)
    (M : Finset (Sym2 V)) (hM : EdgeMatching J M) (O : MatchingOrientation M)
    (A : Finset {e // e ∈ M}) (X Z : Finset V)
    (hZ : ∀ z ∈ Z, FreeOf M z) (i : {e // e ∈ M}) (hi : i ∉ A)
    (v : V) (hvi : v ∈ i.val) (k : ℕ)
    (hpath : ∀ x ∈ (A.image O.root) \ X, ∀ y ∈ (A.image O.root) \ X, x ≠ y →
      ∃ p : List V, PathDensity.InSetPath G.Adj (((A.image O.root) \ X) ∪ Z) p ∧
        p.length+3 = 2*k ∧ p.head? = some x ∧ p.getLast? = some y)
    (hno : ¬∃ u : V, ∃ c : G.Walk u u, c.IsCycle ∧ c.length = 2*k) :
    ((A.image O.partner).filter (G.Adj v)).card ≤ X.card+1 := by
  classical
  let I := A.image O.root
  let S := I \ X
  let B := A.filter fun j ↦ G.Adj v (O.partner j)
  let H := B.filter fun j ↦ O.root j ∈ X
  let L := B.filter fun j ↦ O.root j ∉ X
  have hBR : B.image O.partner = (A.image O.partner).filter (G.Adj v) := by
    ext w
    simp only [B, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨j,⟨hj,hv⟩,rfl⟩
      exact ⟨⟨j,hj,rfl⟩,hv⟩
    · rintro ⟨⟨j,hj,rfl⟩,hv⟩
      exact ⟨j,⟨hj,hv⟩,rfl⟩
  have hBC := Finset.card_image_of_injective B (O.partner_injective hM)
  rw [hBR] at hBC
  have hHX : H.image O.root ⊆ X := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_filter.mp hj).2
  have hHC := Finset.card_le_card hHX
  rw [Finset.card_image_of_injective H (O.root_injective hM)] at hHC
  have hLC : L.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj f hf
    by_contra hne
    obtain ⟨hjB,hjX⟩ := Finset.mem_filter.mp hj
    obtain ⟨hfB,hfX⟩ := Finset.mem_filter.mp hf
    obtain ⟨hjA,hvj⟩ := Finset.mem_filter.mp hjB
    obtain ⟨hfA,hvf⟩ := Finset.mem_filter.mp hfB
    have hjS : O.root j ∈ S := Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨j,hjA,rfl⟩,hjX⟩
    have hfS : O.root f ∈ S := Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨f,hfA,rfl⟩,hfX⟩
    obtain ⟨p,hp,hpl,hph,hpt⟩ := hpath _ hjS _ hfS (fun he ↦ hne (O.root_injective hM he))
    have hJS (j : {e // e ∈ M}) : O.partner j ∉ S ∪ Z := by
      intro hj
      rcases Finset.mem_union.mp hj with hj | hj
      · obtain ⟨f,_,he⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hj).1
        exact O.root_ne_any_partner hM f j he
      · exact hZ _ hj j.val j.property (O.partner_mem j)
    have hiv : v ∉ S ∪ Z := by
      intro hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨f,hf,he⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hv).1
        have hif : i ≠ f := by
          intro he
          exact hi (he.symm ▸ hf)
        exact O.disjoint_indices hM hif hvi (O.root_mem f) he.symm
      · exact hZ _ hv i.val i.property hvi
    have hadj (j : {e // e ∈ M}) : G.Adj (O.root j) (O.partner j) := by
      have h := hM.1 j.val j.property
      rw [O.edge_eq] at h
      exact hJG (show J.Adj (O.root j) (O.partner j) from h)
    obtain ⟨p',hp',hpL⟩ := cycle_from_four_edge_return G (S∪Z) p hp
      (O.root j) (O.root f) (O.partner j) v (O.partner f) hph hpt (hJS j) hiv (hJS f)
      hvj.ne.symm hvf.ne (fun he ↦ hne (O.partner_injective hM he))
      (hadj j) hvj.symm hvf (hadj f).symm
    exact hno ⟨_,p',hp',hpL.trans hpl⟩
  have hU : B ⊆ H ∪ L := by
    intro j hj
    by_cases hjX : O.root j ∈ X
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,hjX⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,hjX⟩)
  have hC := (Finset.card_le_card hU).trans (Finset.card_union_le H L)
  omega

#print axioms cycle_from_four_edge_return
#print axioms dense_light_port_contact_cap
end StrongCliqueWeighted
