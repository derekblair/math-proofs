module

public import K4D9P.Cell43.Comp

/-!
K4D9R.Comp — shape of `H − U` in the (3,4) cell (Mathlib + KGen; extends K4D9P.Cell43.Comp; native, Neon review
pending). `comp_shape4`: if `T = compHalfSum H U = 4` and at least 16 edges of `C` avoid `U`, then the non-isolated
vertices `Wset C U` of `H − U` number at most 9, or they lie in two separated (no C-edge, disjoint) sets of sizes
7 + 3 or 5 + 5, or in three pairwise separated complete sets of sizes 5 + 3 + 3. (Shapes with every `⌊|c|/2⌋ ≤ 1` have
at most 12 edges.)
-/

@[expose] public section
namespace K4D9R
open scoped Classical
open SimpleGraph KGen K4D9P.Cell43

variable {V : Type*} [Fintype V]

theorem others_zero {ι : Type*} [Fintype ι] (f : ι → ℕ) (S : Finset ι)
    (h : ∑ c, f c ≤ ∑ c ∈ S, f c) : ∀ c ∉ S, f c = 0 := by
  intro c hc
  have h1 := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := f) (Finset.subset_univ S)
  have h2 : ∑ x ∈ Finset.univ \ S, f x = 0 := by omega
  exact (Finset.sum_eq_zero_iff.1 h2) c (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hc⟩)

/-- two vertex sets outside `U`, disjoint, with no `C`-edge between them -/
def Sep2 (C : Finset (Sym2 V)) (U A B : Finset V) : Prop :=
  (∀ a ∈ A, a ∉ U) ∧ (∀ b ∈ B, b ∉ U) ∧ (∀ a ∈ A, ∀ b ∈ B, a ≠ b) ∧ (∀ a ∈ A, ∀ b ∈ B, s(a, b) ∉ C)

/-- a vertex set complete in `C` -/
def Cl (C : Finset (Sym2 V)) (A : Finset V) : Prop := ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → s(a, a') ∈ C

section
variable (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V)

local notation "DD" => delGraph (edgeInducedGraph G C hC) U

theorem wset_comp {v : V} (hv : v ∈ Wset C U) : ∃ c : (DD).ConnectedComponent, v ∈ cset G C hC U c ∧
    1 ≤ ((DD).induce c.supp).edgeFinset.card := by
  obtain ⟨hvU, w, hwU, hvw⟩ := mem_Wset.1 hv
  have hv' := (del_mem G C hC U).2 hvU
  have hw' := (del_mem G C hC U).2 hwU
  have hadj : (DD).Adj ⟨v, hv'⟩ ⟨w, hw'⟩ := (del_adj G C hC U).2 hvw
  refine ⟨(DD).connectedComponentMk ⟨v, hv'⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv', ?_⟩, ec_pos G C hC U hadj⟩
  rw [ConnectedComponent.mem_supp_iff]

theorem wset_sub (S : Finset (DD).ConnectedComponent)
    (hS : ∀ c ∉ S, ((DD).induce c.supp).edgeFinset.card = 0) : Wset C U ⊆ S.biUnion (cset G C hC U) := by
  intro v hv
  obtain ⟨c, hvc, h1⟩ := wset_comp G C hC U hv
  by_cases hc : c ∈ S
  · exact Finset.mem_biUnion.2 ⟨c, hc, hvc⟩
  · have := hS c hc; omega

theorem sep_of_comp {c0 c1 : (DD).ConnectedComponent} (hne : c0 ≠ c1) :
    Sep2 C U (cset G C hC U c0) (cset G C hC U c1) := by
  refine ⟨fun a ha => (del_mem G C hC U).1 (Finset.mem_filter.1 ha).2.1,
    fun a ha => (del_mem G C hC U).1 (Finset.mem_filter.1 ha).2.1, ?_, ?_⟩
  · intro a ha b hb hab
    subst hab
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨h1', h2'⟩ := (Finset.mem_filter.1 hb).2
    rw [ConnectedComponent.mem_supp_iff] at h2 h2'
    exact hne (h2.symm.trans h2')
  · intro a ha b hb hab
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨h1', h2'⟩ := (Finset.mem_filter.1 hb).2
    rw [ConnectedComponent.mem_supp_iff] at h2 h2'
    have hadj : (DD).Adj ⟨a, h1⟩ ⟨b, h1'⟩ := (del_adj G C hC U).2 hab
    have := ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    exact hne (h2.symm.trans (this.trans h2'))

theorem cl_of_comp (c : (DD).ConnectedComponent)
    (hc : ((DD).induce c.supp).edgeFinset.card = c.supp.ncard.choose 2) : Cl C (cset G C hC U c) := by
  intro a ha a' ha' hne
  obtain ⟨ha1, ha2⟩ := (Finset.mem_filter.1 ha).2
  obtain ⟨ha1', ha2'⟩ := (Finset.mem_filter.1 ha').2
  have hcard : Fintype.card c.supp = c.supp.ncard := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  have := complete_of_card ((DD).induce c.supp) (by rw [hcard]; exact hc) ⟨⟨a, ha1⟩, ha2⟩ ⟨⟨a', ha1'⟩, ha2'⟩
    (fun h => hne (by simpa using congrArg (fun x => x.1.1) h))
  rw [SimpleGraph.induce_adj] at this
  exact (del_adj G C hC U).1 this

theorem comp_shape4 (hT : compHalfSum (edgeInducedGraph G C hC) U = 4)
    (hE : 16 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card) :
    (Wset C U).card ≤ 9 ∨
    (∃ A B : Finset V, A.card = 7 ∧ B.card = 3 ∧ Sep2 C U A B ∧ Wset C U ⊆ A ∪ B) ∨
    (∃ A B : Finset V, A.card = 5 ∧ B.card = 5 ∧ Sep2 C U A B ∧ Wset C U ⊆ A ∪ B) ∨
    (∃ A B B' : Finset V, A.card = 5 ∧ B.card = 3 ∧ B'.card = 3 ∧ Sep2 C U A B ∧ Sep2 C U A B' ∧ Sep2 C U B B' ∧
      Cl C A ∧ Cl C B ∧ Cl C B' ∧ Wset C U ⊆ A ∪ B ∪ B') := by
  set t : (DD).ConnectedComponent → ℕ := fun c => c.supp.ncard / 2 with ht
  set ec : (DD).ConnectedComponent → ℕ := fun c => ((DD).induce c.supp).edgeFinset.card with hecd
  have hEd : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ ∑ c, ec c :=
    (avoid_le_del G C hC U).trans (card_edgeFinset_delGraph_eq_sum_components (edgeInducedGraph G C hC) U).le
  have hTs : ∑ c, t c = 4 := hT
  have htle : ∀ c, t c ≤ 4 := fun c => by
    have := Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    omega
  have hec : ∀ c, ec c ≤ t c * (2 * t c + 1) := fun c =>
    (ec_le_choose G C hC U c).trans (choose_two_le_half _)
  have hch : ∀ c, ec c ≤ c.supp.ncard.choose 2 := fun c => ec_le_choose G C hC U c
  have hzero : ∀ c, t c = 0 → ec c = 0 := by
    intro c h; have := hec c; rw [h] at this; omega
  have hcs : ∀ c, (cset G C hC U c).card = c.supp.ncard := fun c => cset_card G C hC U c
  -- the sub-sum over a set S of components
  have hsub : ∀ S : Finset (DD).ConnectedComponent, ∑ c ∈ S, t c ≤ 4 := fun S => by
    rw [← hTs]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have hrest : ∀ S : Finset (DD).ConnectedComponent, ∑ c ∈ S, t c = 4 → ∀ c ∉ S, ec c = 0 := by
    intro S hS c hc
    exact hzero c (others_zero t S (by rw [hTs, hS]) c hc)
  have hEsum : ∀ S : Finset (DD).ConnectedComponent, ∑ c ∈ S, t c = 4 →
      (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ ∑ c ∈ S, ec c := by
    intro S hS
    have : ∑ c, ec c = ∑ c ∈ S, ec c :=
      (Finset.sum_subset (Finset.subset_univ S) fun c _ hc => hrest S hS c hc).symm
    omega
  have hWS : ∀ S : Finset (DD).ConnectedComponent, ∑ c ∈ S, t c = 4 → Wset C U ⊆ S.biUnion (cset G C hC U) :=
    fun S hS => wset_sub G C hC U S (hrest S hS)
  -- a second component when the first is not everything
  have hnext : ∀ S : Finset (DD).ConnectedComponent, ∑ c ∈ S, t c < 4 → ∃ c ∉ S, 1 ≤ t c := by
    intro S hS
    by_contra hno
    push Not at hno
    have : ∑ c, t c = ∑ c ∈ S, t c :=
      (Finset.sum_subset (Finset.subset_univ S) fun c _ hc => by have := hno c hc; omega).symm
    omega
  by_cases hA : ∃ c0, 3 ≤ t c0
  · obtain ⟨c0, hc0⟩ := hA
    by_cases h4 : t c0 = 4
    · left
      have hS : ∑ c ∈ {c0}, t c = 4 := by rw [Finset.sum_singleton]; exact h4
      have h1 := Finset.card_le_card (hWS {c0} hS)
      rw [Finset.singleton_biUnion, hcs] at h1
      have : c0.supp.ncard / 2 = 4 := h4
      omega
    · have h3 : t c0 = 3 := by have := htle c0; omega
      obtain ⟨c1, hc1, h1⟩ := hnext {c0} (by rw [Finset.sum_singleton]; omega)
      have hne : c0 ≠ c1 := fun h => hc1 (by rw [h]; exact Finset.mem_singleton_self _)
      have hp := hsub {c0, c1}
      rw [Finset.sum_pair hne] at hp
      have hS : ∑ c ∈ {c0, c1}, t c = 4 := by rw [Finset.sum_pair hne]; omega
      have hW := hWS {c0, c1} hS
      rw [Finset.biUnion_insert, Finset.singleton_biUnion] at hW
      have hn0 : c0.supp.ncard / 2 = 3 := h3
      have hn1 : c1.supp.ncard / 2 = 1 := by have h : t c1 = 1 := (by omega); exact h
      by_cases hsm : c0.supp.ncard + c1.supp.ncard ≤ 9
      · left
        have := (Finset.card_le_card hW).trans (Finset.card_union_le _ _)
        rw [hcs, hcs] at this; omega
      · right; left
        refine ⟨cset G C hC U c0, cset G C hC U c1, by rw [hcs]; omega, by rw [hcs]; omega,
          sep_of_comp G C hC U hne, hW⟩
  · push Not at hA
    by_cases hB : ∃ c0, t c0 = 2
    · obtain ⟨c0, hc0⟩ := hB
      obtain ⟨c1, hc1, h1⟩ := hnext {c0} (by rw [Finset.sum_singleton]; omega)
      have hne : c0 ≠ c1 := fun h => hc1 (by rw [h]; exact Finset.mem_singleton_self _)
      have hp := hsub {c0, c1}
      rw [Finset.sum_pair hne] at hp
      by_cases h2 : t c1 = 2
      · have hS : ∑ c ∈ {c0, c1}, t c = 4 := by rw [Finset.sum_pair hne]; omega
        have hW := hWS {c0, c1} hS
        rw [Finset.biUnion_insert, Finset.singleton_biUnion] at hW
        have hn0 : c0.supp.ncard / 2 = 2 := hc0
        have hn1 : c1.supp.ncard / 2 = 2 := h2
        by_cases hsm : c0.supp.ncard + c1.supp.ncard ≤ 9
        · left
          have := (Finset.card_le_card hW).trans (Finset.card_union_le _ _)
          rw [hcs, hcs] at this; omega
        · right; right; left
          refine ⟨cset G C hC U c0, cset G C hC U c1, by rw [hcs]; omega, by rw [hcs]; omega,
            sep_of_comp G C hC U hne, hW⟩
      · have h11 : t c1 = 1 := by omega
        obtain ⟨c2, hc2, h2'⟩ := hnext {c0, c1} (by rw [Finset.sum_pair hne]; omega)
        have hne02 : c0 ≠ c2 := fun h => hc2 (by rw [h]; simp)
        have hne12 : c1 ≠ c2 := fun h => hc2 (by rw [h]; simp)
        have hnot : c0 ∉ ({c1, c2} : Finset _) := by simp [hne, hne02]
        have hsum3 : ∑ c ∈ {c0, c1, c2}, t c = t c0 + (t c1 + t c2) := by
          rw [Finset.sum_insert hnot, Finset.sum_pair hne12]
        have hp3 := hsub {c0, c1, c2}
        rw [hsum3] at hp3
        have hS : ∑ c ∈ {c0, c1, c2}, t c = 4 := by rw [hsum3]; omega
        have hE3 := hEsum {c0, c1, c2} hS
        rw [Finset.sum_insert hnot, Finset.sum_pair hne12] at hE3
        have hW := hWS {c0, c1, c2} hS
        rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion] at hW
        have hn0 : c0.supp.ncard / 2 = 2 := hc0
        have hn1 : c1.supp.ncard / 2 = 1 := h11
        have hn2 : c2.supp.ncard / 2 = 1 := by have h : t c2 = 1 := (by omega); exact h
        have b0 := hch c0; have b1 := hch c1; have b2 := hch c2
        have k0 : c0.supp.ncard = 4 ∨ c0.supp.ncard = 5 := by omega
        have k1 : c1.supp.ncard = 2 ∨ c1.supp.ncard = 3 := by omega
        have k2 : c2.supp.ncard = 2 ∨ c2.supp.ncard = 3 := by omega
        have hE' : 16 ≤ ec c0 + (ec c1 + ec c2) := by omega
        -- tightness: K5 + K3 + K3
        have t0 : c0.supp.ncard = 5 ∧ c1.supp.ncard = 3 ∧ c2.supp.ncard = 3 := by
          rcases k0 with k0 | k0 <;> rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;>
            rw [k0] at b0 <;> rw [k1] at b1 <;> rw [k2] at b2 <;> simp [Nat.choose] at b0 b1 b2 <;> omega
        obtain ⟨t0, t1, t2⟩ := t0
        rw [t0] at b0; rw [t1] at b1; rw [t2] at b2
        have c52 : Nat.choose 5 2 = 10 := by decide
        have c32 : Nat.choose 3 2 = 3 := by decide
        rw [c52] at b0; rw [c32] at b1 b2
        right; right; right
        refine ⟨cset G C hC U c0, cset G C hC U c1, cset G C hC U c2, by rw [hcs]; omega, by rw [hcs]; omega,
          by rw [hcs]; omega, sep_of_comp G C hC U hne, sep_of_comp G C hC U hne02, sep_of_comp G C hC U hne12,
          cl_of_comp G C hC U c0 (by rw [t0, c52]; exact (show ec c0 = 10 by omega)), cl_of_comp G C hC U c1 (by rw [t1, c32]; exact (show ec c1 = 3 by omega)),
          cl_of_comp G C hC U c2 (by rw [t2, c32]; exact (show ec c2 = 3 by omega)), ?_⟩
        rw [Finset.union_assoc]; exact hW
    · exfalso
      push Not at hB
      have hle : ∑ c, ec c ≤ ∑ c, t c * 3 := by
        refine Finset.sum_le_sum fun c _ => ?_
        have := hec c
        have h1 : t c ≤ 1 := by have := hA c; have := hB c; omega
        rcases (by omega : t c = 0 ∨ t c = 1) with h | h <;> rw [h] at this ⊢ <;> omega
      rw [← Finset.sum_mul, hTs] at hle
      omega

end
end K4D9R
end
