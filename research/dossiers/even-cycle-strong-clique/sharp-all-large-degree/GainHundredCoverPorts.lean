import CoverGraphSupply
import GainHundredRichIndex
import QuadraticAssembly

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The geometric small-cover construction bounds the actual number of
light matching pairs rich in ambient heavy-mate contacts. -/
theorem cover_rich_pair_bound (G J : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel J.Adj] (hJG : J ≤ G) (hs : StrongSelection G J)
    (M : Finset (Sym2 V)) (hM : EdgeMatching J M) (O : MatchingOrientation M)
    (A : Finset {e // e ∈ M}) (H : Finset V)
    (k l : ℕ) (hk : 3 ≤ k) (hl : 2 ≤ l) (hlk : l ≤ k)
    (hv : A.card+l+1 = 2*k)
    (hHeavy : ∀ i ∈ A, 2*k-2 ≤ ((freeVertices M).filter (J.Adj (O.root i))).card)
    (hno : ¬∃ u : V, ∃ c : G.Walk u u, c.IsCycle ∧ c.length = 2*k)
    (hH : H ⊆ A.image O.root)
    (cl : ∀ x ∈ (A.image O.root) \ H, ∀ y ∈ (A.image O.root) \ H,
      x ≠ y → G.Adj x y)
    (hPath : ∀ t, PathDensity.InSetPath (Gᶜ).Adj (A.image O.root) t → t.length ≤ l+1)
    (hb : 5*H.card+4*(l/3+1)+l/2 ≤ A.card)
    (hFree : 3*H.card+2*(l/3+1)+4 ≤ A.card)
    (hRich : 2*(l/3+1)+H.card ≤ A.card/2+1) :
    let B := (Finset.univ : Finset {e // e ∈ M}) \ A
    let P := fun p : V ↦ A.card/2 < ((A.image O.partner).filter (G.Adj p)).card
    (B.filter fun i ↦ P (O.root i) ∨ P (O.partner i)).card ≤ l/3 := by
  classical
  let I := A.image O.root
  let L := I \ H
  let Z := freeVertices M
  let U := A.image O.partner
  let B := (Finset.univ : Finset {e // e ∈ M}) \ A
  let R := B.image O.root ∪ B.image O.partner
  let P := fun p : V ↦ A.card/2 < (U.filter (G.Adj p)).card
  have hLI : L ⊆ I := Finset.sdiff_subset
  have hIC : I.card = A.card := Finset.card_image_of_injective _ (O.root_injective hM)
  have hLC : L.card = I.card-H.card := Finset.card_sdiff_of_subset hH
  have hSub : H.card ≤ I.card := Finset.card_le_card hH
  have hLH : Disjoint L H := Finset.disjoint_left.mpr fun a ha hh ↦ (Finset.mem_sdiff.mp ha).2 hh
  have hCover : I ⊆ L∪H := by
    intro x hx
    by_cases h : x ∈ H
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  have hIU : Disjoint I U := by
    rw [Finset.disjoint_left]
    intro z hzI hzU
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hzI
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hzU
    exact O.root_ne_any_partner hM i j (hi.trans hj.symm)
  have hBR : ∀ x ∈ R, ∃ i, i ∉ A ∧ x ∈ i.val := by
    intro x hx
    rcases Finset.mem_union.mp hx with hr | hp
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
      exact ⟨i,(Finset.mem_sdiff.mp hi).2,O.root_mem i⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      exact ⟨i,(Finset.mem_sdiff.mp hi).2,O.partner_mem i⟩
  have hIR : Disjoint I R := by
    rw [Finset.disjoint_left]
    intro x hI hR
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨j,hj,hEdge⟩ := hBR _ hR
    exact O.disjoint_indices hM (i := i) (j := j) (fun he ↦ hj (he ▸ hi)) (O.root_mem i) hEdge rfl
  have hUR : Disjoint U R := by
    rw [Finset.disjoint_left]
    intro x hU hR
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨j,hj,hEdge⟩ := hBR _ hR
    exact O.disjoint_indices hM (i := i) (j := j) (fun he ↦ hj (he ▸ hi)) (O.partner_mem i) hEdge rfl
  have noFree (i : {e // e ∈ M}) {x : V} (hx : x ∈ i.val) (hz : x ∈ Z) : False :=
    (mem_freeVertices M x).mp hz i.val i.property hx
  have hIZ : ∀ x ∈ I, x ∉ Z := by
    intro x hx hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact noFree i (O.root_mem i) hz
  have hOff : Disjoint (U∪R) (H∪Z) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_union.mp hx with hU | hR <;>
      rcases Finset.mem_union.mp hy with hH' | hZ'
    · exact Finset.disjoint_left.mp hIU (hH hH') hU
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hU
      exact noFree i (O.partner_mem i) hZ'
    · exact Finset.disjoint_left.mp hIR (hH hH') hR
    · obtain ⟨i,_,hE⟩ := hBR _ hR
      exact noFree i hE hZ'
  obtain ⟨ports,hpR,hpP,hcp⟩ := O.rich_port_set hM B P
  by_cases hA : A.Nonempty
  · obtain ⟨i,hi⟩ := hA
    obtain ⟨mate,hm⟩ := O.exists_mate_map hM (O.root i)
    have hMate : ∀ a ∈ L, mate a ∈ U := by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (hLI ha)
      rw [hm]
      exact Finset.mem_image.mpr ⟨j,hj,rfl⟩
    have hInj : ∀ a ∈ L, ∀ b ∈ L, mate a = mate b → a = b := by
      intro a ha b hb hh
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hLI ha)
      obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp (hLI hb)
      rw [hm,hm] at hh
      exact congrArg O.root (O.partner_injective hM hh)
    have hAdj : ∀ a ∈ L, G.Adj a (mate a) := by
      intro a ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hLI ha)
      rw [hm]
      have hj := hM.1 j.val j.property
      rw [O.edge_eq j] at hj
      exact hJG hj
    have hSupply : ∀ a ∈ I, 2*k-2 ≤ (Z.filter (J.Adj a)).card := by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
      exact hHeavy j hj
    have hPRich : ∀ p ∈ ports, I.card/2 < (I.filter (fun a ↦ G.Adj (mate a) p)).card := by
      intro p hp
      rw [hIC,O.mate_filter_card hM A mate hm (fun u ↦ G.Adj u p)]
      have he : U.filter (fun u ↦ G.Adj u p) = U.filter (G.Adj p) := by
        ext u
        exact ⟨fun hu ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2.symm⟩,
          fun hu ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2.symm⟩⟩
      rw [he]
      exact hpP p hp
    have h := cover_forbids_many_rich_ports G J hJG hs I L H Z U R hLI hH hCover hLH
      (Finset.disjoint_left.mpr fun _ ha ↦ hIZ _ (hLI ha))
      (Finset.disjoint_left.mpr fun _ ha ↦ hIZ _ (hH ha))
      (Finset.disjoint_left.mpr fun _ ha hb' ↦ Finset.disjoint_left.mp hIU (hLI ha) hb')
      (Finset.disjoint_left.mpr fun _ ha hb' ↦ Finset.disjoint_left.mp hIR (hLI ha) hb')
      hUR hOff cl k l hk hl hlk (by omega) (by omega) (by omega)
      (by rw [hIC]; exact hRich) hPath hIZ hSupply hno mate hMate hInj hAdj ports hpR hPRich
    change (B.filter fun i ↦ P (O.root i) ∨ P (O.partner i)).card ≤ l/3
    exact hcp ▸ h
  · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    simp [he]

#print axioms cover_rich_pair_bound
end StrongCliqueWeighted
