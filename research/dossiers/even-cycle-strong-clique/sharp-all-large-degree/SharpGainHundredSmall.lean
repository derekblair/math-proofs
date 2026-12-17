import SharpGainHundredSmallMatching
import GainHundredCoverSplit

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W] [Fintype W]

/-- The stronger cutoff holds throughout the small-deficit window
2 ≤ ℓ ≤ 2*floor((k−1)/100)+1. The complement's cover or matching is
constructed from the given heavy decomposition, not an extra premise. -/
theorem sharp_gain_hundred_small_deficit (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 201 ≤ k) (hcap : M.card ≤ 2*k-1)
    (hdg : 7*(k-1)-(k-1)/100 ≤ Δ)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ)
    (O : MatchingOrientation M) (A : Finset {e // e ∈ M})
    (hSmall : (2*k-1)-A.card ≤ 2*((k-1)/100)+1)
    (hlow : 2 ≤ (2*k-1)-A.card)
    (hP : ∀ i, i ∈ A ↔ 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card)
    (hO : ∀ i, 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.partner i))).card →
      2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card) :
    H.edgeFinset.card + (2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  classical
  let I := A.image O.root
  let Z := freeVertices M
  let l := (2*k-1)-A.card
  letI : DecidableRel (Gᶜ).Adj := Classical.decRel _
  let X := I.filter fun x ↦ (21*I.card)/100 < (I.filter ((Gᶜ).Adj x)).card
  have hIC : I.card = A.card := Finset.card_image_of_injective _ (O.root_injective hM.1)
  have hQN : A.card ≤ 2*k-1 := (by simpa using Finset.card_le_card (Finset.subset_univ A) : A.card ≤ M.card).trans hcap
  have hql : A.card+l = 2*k-1 := by dsimp [l]; omega
  have hqk : k < I.card := by rw [hIC]; omega
  have hI : I.card ≤ 2*k-1 := by rw [hIC]; exact hQN
  have hIZ (x : W) (hx : x ∈ I) : x ∉ Z := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    intro hz
    exact (mem_freeVertices M _).mp hz i.val i.property (O.root_mem i)
  have hheavy (x : W) (hx : x ∈ I) : 2*k-2 ≤ (Z.filter (H.Adj x)).card := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (hP i).mp hi
  have hPath : ∀ p, PathDensity.InSetPath (Gᶜ).Adj I p → p.length ≤ l+1 := by
    intro p hp
    obtain ⟨hn,hchain,hmem⟩ := hp
    let t := p.attach.map
      (fun a ↦ (⟨a.val, hmem a.val a.property⟩ : {x : W // x ∈ I}))
    have hmap : t.map Subtype.val = p := by
      change List.map Subtype.val (List.map _ p.attach) = p
      rw [List.map_map]
      change p.attach.map (fun i ↦ id i.val) = p
      rw [List.attach_map_val, List.map_id]
    have hnd : t.Nodup := List.Nodup.of_map Subtype.val (by simpa [hmap] using hn)
    have hmissing : t.IsChain (fun a b ↦ ¬ G.Adj a.val b.val) := by
      rw [← List.isChain_map (R := fun a b ↦ ¬ G.Adj a b) Subtype.val, hmap]
      exact hchain.imp (fun a b h ↦ (SimpleGraph.compl_adj G a b).mp h |>.2)
    have ht : t.length = p.length := by
      simpa only [List.length_map] using congrArg List.length hmap
    have hp' := no_long_missing_path_on_heavy_core G H hHG hstrong I Z k
      (by omega) hqk hI hIZ hheavy hno t hnd hmissing
    omega
  have hRemoved : 21*X.card < 100*l :=
    high_missing_set_bound Gᶜ I l (by omega) hPath
  have hXI : X ⊆ I := Finset.filter_subset _ _
  rcases finite_cover_or_matching Gᶜ I X hXI l with ⟨C,hCI,hCC,hFree⟩ | ⟨N,hN,hNC,hNS⟩
  · have hClique : ∀ x ∈ I \ C, ∀ y ∈ I \ C, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      by_contra hA
      exact hFree x hx y hy ((SimpleGraph.compl_adj G x y).mpr ⟨hxy,hA⟩)
    exact sharp_gain_hundred_small_cover G H hHG hstrong M hM k Δ hk hcap hdg hno hd O A
      C X.card hSmall hlow hRemoved hCC hCI hClique hPath hP hO
  · have hLow : ∀ x ∈ I \ X,
        ((I \ X).filter (fun y ↦ y ≠ x ∧ ¬G.Adj x y)).card ≤ (21*A.card)/100 := by
      intro x hx
      obtain ⟨hxI,hxX⟩ := Finset.mem_sdiff.mp hx
      have hD : (I.filter ((Gᶜ).Adj x)).card ≤ (21*I.card)/100 :=
        Nat.le_of_not_gt (fun h ↦ hxX (Finset.mem_filter.mpr ⟨hxI,h⟩))
      rw [hIC] at hD
      apply le_trans (Finset.card_le_card ?_) hD
      intro y hy
      obtain ⟨hyS,hyx,hNxy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hyS).1,
        (SimpleGraph.compl_adj G x y).mpr ⟨hyx.symm,hNxy⟩⟩
    exact sharp_gain_hundred_small_matching G H hHG hstrong M hM k Δ hk hcap hdg hno hd
      O A X N hSmall hlow hRemoved hXI hLow hN hNC hNS hP hO

#print axioms sharp_gain_hundred_small_deficit
end StrongCliqueWeighted
