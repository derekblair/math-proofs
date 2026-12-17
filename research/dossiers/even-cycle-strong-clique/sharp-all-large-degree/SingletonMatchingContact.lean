import MissingMatchingReturn
import DenseBlockReturn

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

/-- Too many low-mate contacts create a five-vertex return word
for the cheaper singleton matching cycle. -/
theorem singleton_light_port_contact_cap (G J : SimpleGraph V)
    [DecidableRel G.Adj] (hJG : J ≤ G)
    (M : Finset (Sym2 V)) (hM : EdgeMatching J M) (O : MatchingOrientation M)
    (A : Finset {e // e ∈ M}) (X Z : Finset V)
    (hZ : ∀ z ∈ Z, FreeOf M z) (i : {e // e ∈ M}) (hi : i ∉ A)
    (v : V) (hvi : v ∈ i.val) (k : ℕ)
    (N : Finset (Sym2 V)) (hN : EdgeMatching Gᶜ N)
    (hIn : ∀ e ∈ N, ∀ a ∈ e, a ∈ (A.image O.root) \ X)
    (D m : ℕ) (hmN : m+2 ≤ N.card)
    (hSZ : Disjoint ((A.image O.root) \ X) Z)
    (hCap : ∀ a ∈ ((A.image O.root) \ X),
        (((A.image O.root) \ X).filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D)
    (hSpace : 2*D+3*(m+1) ≤ ((A.image O.root) \ X).card)
    (hLen : ((A.image O.root) \ X).card+m+3=2*k)
    (hPool : ∀ a ∈ ((A.image O.root) \ X), ∀ b ∈ ((A.image O.root) \ X), Gᶜ.Adj a b →
      m ≤ (Z.filter (fun z ↦ G.Adj a z ∧ G.Adj z b)).card)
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
    let x := O.root j
    let y := O.root f
    let a := O.partner j
    let b := O.partner f
    let p := [x,a,v,b,y]
    have hxy : x ≠ y := fun he ↦ hne (O.root_injective hM he)
    have haS := hJS j
    have hbS := hJS f
    have hab : a ≠ b := fun he ↦ hne (O.partner_injective hM he)
    have hax : x ≠ a := O.root_ne_any_partner hM j j
    have hbx : x ≠ b := O.root_ne_any_partner hM j f
    have hay : y ≠ a := O.root_ne_any_partner hM f j
    have hby : y ≠ b := O.root_ne_any_partner hM f f
    have hxv : x ≠ v := fun he ↦ hiv (Finset.mem_union_left _ (he ▸ hjS))
    have hyv : y ≠ v := fun he ↦ hiv (Finset.mem_union_left _ (he ▸ hfS))
    have hav : a ≠ v := hvj.ne.symm
    have hvb : v ≠ b := hvf.ne
    have hNodup : p.Nodup := by
      simp [p,hxy,hab,hax,hbx,hay.symm,hby.symm,hxv,hyv.symm,hav,hvb]
    have hA : AnchoredBlock G.Adj S p := by
      have ha : G.Adj x a := hadj j
      have hv₁ : G.Adj a v := hvj.symm
      have hv₂ : G.Adj v b := hvf
      have hb : G.Adj b y := (hadj f).symm
      have hxS : x ∈ S := hjS
      have hyS : y ∈ S := hfS
      simp [p,AnchoredBlock,hxS,hyS,ha,hv₁,hv₂,hb,List.isChain_cons_cons]
    have hOther : ∀ w ∈ p, w ≠ x → w ≠ y → w ∉ S ∪ Z := by
      intro w hw hwx hwy
      simp only [p,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl
      · exact (hwx rfl).elim
      · exact haS
      · exact hiv
      · exact hbS
      · exact (hwy rfl).elim
    obtain ⟨u,c,hC,hCL⟩ := singleton_matching_return_cycle G S Z hSZ N hN hIn D m hmN hCap
      hSpace hPool x y hjS hfS p hA hNodup (by simp [p]) (by simp [p]) (by simp [p]) hOther
    have hLen' : S.card+m+3=2*k := hLen
    have hFive : p.length = 5 := rfl
    have hSum : S.card+m+p.length = 2*k+2 := by omega
    exact hno ⟨u,c,hC,Nat.add_right_cancel (hCL.trans hSum)⟩
  have hU : B ⊆ H ∪ L := by
    intro j hj
    by_cases hjX : O.root j ∈ X
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,hjX⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,hjX⟩)
  have hC := (Finset.card_le_card hU).trans (Finset.card_union_le H L)
  omega

#print axioms singleton_light_port_contact_cap
end StrongCliqueWeighted
