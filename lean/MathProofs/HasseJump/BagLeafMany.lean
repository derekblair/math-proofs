import MathProofs.HasseJump.BagLeafPriceGuide

/-! # Simultaneous rounding with arbitrarily many inputs

The child regions may intersect inside the local bag. Their private
contributions are disjoint, and strict majority awards the slack to
at most one child. The outgoing step can use the minimum price of
the actual mask even when the incoming prices are different.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Select Slack Price

variable {ι : Type} [Fintype ι] {n K : ℕ} {W U S : Area n} {D : ι → Area n}
  {G : Fin n → Fin n → Bool}

def region (U : Area n) (D : ι → Area n) := U ∪ univ.biUnion D

def Apart (U : Area n) (D : ι → Area n) :=
  ∀ i j, i ≠ j → D i ∩ D j ⊆ U

theorem private_sum (W : Area n) (apart : Apart U D) (sub : S ⊆ U) :
    amount W (region U D) S =
      amount W U S + ∑ i, amount W (D i) (U ∩ D i) := by
  let part := fun i => (W ∩ D i) \ (U ∩ D i)
  have eq : (W ∩ region U D) \ S = ((W ∩ U) \ S) ∪ univ.biUnion part := by
    ext x
    simp only [mem_union,mem_sdiff,mem_inter,region,mem_biUnion,part,mem_univ,true_and]
    constructor
    · rintro ⟨⟨w,h|⟨i,m⟩⟩,off⟩
      · exact Or.inl ⟨⟨w,h⟩,off⟩
      by_cases u : x ∈ U
      · exact Or.inl ⟨⟨w,u⟩,off⟩
      exact Or.inr ⟨i,⟨w,m⟩,fun h => u h.1⟩
    rintro (⟨⟨w,u⟩,off⟩|⟨i,⟨w,m⟩,off⟩)
    · exact ⟨⟨w,Or.inl u⟩,off⟩
    exact ⟨⟨w,Or.inr ⟨i,m⟩⟩,fun s => off ⟨sub s,m⟩⟩
  have dis : Disjoint ((W ∩ U) \ S) (univ.biUnion part) := by
    refine disjoint_left.mpr fun x a b => ?_
    obtain ⟨i,_,m⟩ := mem_biUnion.mp b
    exact (mem_sdiff.mp m).2 (mem_inter.mpr
      ⟨(mem_inter.mp (mem_sdiff.mp a).1).2,(mem_inter.mp (mem_sdiff.mp m).1).2⟩)
  have pair : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint part := by
    intro i _ j _ ne
    refine disjoint_left.mpr fun x a b => ?_
    have l := (mem_inter.mp (mem_sdiff.mp a).1).2
    have r := (mem_inter.mp (mem_sdiff.mp b).1).2
    exact (mem_sdiff.mp a).2 (mem_inter.mpr ⟨apart i j ne (mem_inter.mpr ⟨l,r⟩),l⟩)
  unfold amount
  rw [eq,card_union_of_disjoint dis,card_biUnion pair]

theorem reserve_sum {p q x : ι → ℕ} {h u σ : ℕ}
    (sep : ∀ i j, i ≠ j → p i ≤ q j) (down : ∀ i, h ≤ q i)
    (le : ∀ i, x i ≤ reserve (q i) σ (p i)) :
    u + ∑ i, x i ≤ reserve h σ (u + ∑ i, p i) := by
  classical
  refine (Nat.add_le_add_left (sum_le_sum (s := univ) (fun i _ => le i)) _).trans ?_
  unfold reserve
  rw [sum_add_distrib,← Nat.add_assoc]
  apply Nat.add_le_add_left
  by_cases some : ∃ i, q i < p i
  · obtain ⟨i,m⟩ := some
    have lo : p i ≤ ∑ j, p j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hi : h < u + ∑ j, p j := by have := down i; omega
    rw [sum_eq_single_of_mem i (mem_univ i),ite_eq_left m,ite_eq_left hi]
    intro j _ ne
    have l := sep j i ne
    have r := sep i j ne.symm
    exact ite_eq_right (by omega)
  rw [sum_eq_zero (fun i _ => ite_eq_right (show ¬ q i < p i from fun m => some ⟨i,m⟩))]
  exact Nat.zero_le _

theorem majority_le {x : ι → ℕ} (apart : Apart U D) (sub : S ⊆ U)
    (le : ∀ i, x i ≤ majority K W (D i) (U ∩ D i)) :
    amount W U S + ∑ i, x i ≤ majority K W (region U D) S := by
  unfold majority bound at le ⊢
  rw [private_sum W apart sub]
  refine reserve_sum ?_ ?_ le
  · intro i j ne
    exact other_le W fun _ m => mem_inter.mpr
      ⟨apart j i ne.symm m,(mem_inter.mp m).2⟩
  intro i
  have incl : D i ⊆ region U D := fun _ m =>
    mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,m⟩)
  exact card_le_card (sdiff_subset_sdiff (subset_refl W) incl)

theorem majority_allowed {E : Area n} (linked : OpenLinked G W) (fit : W.card ≤ K)
    (sub : S ⊆ E) :
    majority K W E S ∈ loads (price G E S (W ∩ S)) (K - (W ∩ S).card) := by
  obtain ⟨ok,_,size,_⟩ := optimum G E S (W ∩ S)
  obtain ⟨_,sep⟩ := ok.ordered inter_subset_right
  rw [← size]
  exact majority_mem linked fit sub sep

theorem step {x : ι → ℕ} (linked : OpenLinked G W) (fit : W.card ≤ K)
    (apart : Apart U D) (sub : S ⊆ U)
    (le : ∀ i, x i ≤ majority K W (D i) (U ∩ D i)) :
    Step (price G (region U D) S (W ∩ S)) K (W ∩ S).card
      (majority K W (region U D) S) (amount W U S + ∑ i, x i) :=
  step_of_le ((card_le_card inter_subset_left).trans fit)
    (majority_allowed linked fit (sub.trans subset_union_left)) (majority_le apart sub le)

/-- The same suitable decomposition works for every number of inputs
and every choice of incoming charges, including inactive slots. -/
theorem simultaneous {k : ℕ} (sym : ∀ x y, G x y = G y x)
    (width : TreewidthLE (fun x y => G x y = true) k) :
    ∃ g, Fatness.Feasible G k g ∧ ∀ W ∈ g.bags, ∀ (m : ℕ) (U S : Area n)
      (D : Fin m → Area n), Apart U D → S ⊆ U →
        (∀ i, majority (k+1) W (D i) (U ∩ D i) ∈
          loads (price G (D i) (U ∩ D i) (W ∩ (U ∩ D i))) (k+1 - (W ∩ (U ∩ D i)).card)) ∧
        ∀ x : Fin m → ℕ, (∀ i, x i ≤ majority (k+1) W (D i) (U ∩ D i)) →
          Step (price G (region U D) S (W ∩ S)) (k+1) (W ∩ S).card
            (majority (k+1) W (region U D) S) (amount W U S + ∑ i, x i) := by
  obtain ⟨g,f,linked⟩ := Fatness.all_openLinked (k := k) sym
    (Fatness.from_treewidth (fun _ _ e => e) width)
  refine ⟨g,f,fun W w _ _ _ _ apart sub => ?_⟩
  exact ⟨fun _ => majority_allowed (linked W w) (f.2.2.2 W w) inter_subset_right,
    fun _ le => step (linked W w) (f.2.2.2 W w) apart sub le⟩

end HasseJump.Frontier.Detour.Leaf.Port.Many
