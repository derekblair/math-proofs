module

public import K4D9F.C16

/-!
K4D9F.C25a — cell (2,5) arithmetic and the `[3,2]` closure (DESIGN_REST_NEON §8(a), §10(b); native, Neon review pending).
`arith25`: a profile with `Σ t = 5` and no `t = 5` component has `e ≤ 24`, given the `[4,1]` and `[3,2]` pair bounds.
`dense8`: an 8-set with ≥ 22 C-edges has a 7-subset with ≥ 17 (7-sparsity + handshake). `comp32`: `[3,2]` pairs have
`e + e' ≤ 24` (K5 − e in one, K3 in the other: `no_k5m_k3`).
-/

@[expose] public section
namespace K4D9F.C25
open scoped Classical
open SimpleGraph KGen K4D10M K4D10F K4D9M.LadSC K4D9F.C16

/-- superadditive bound for profiles with every `t ≤ 2` -/
def mB (t : ℕ) : ℕ := [0, 3, 10, 13, 20, 23].getD t 23

theorem mB_superadd {a b : ℕ} (hab : a + b ≤ 5) : mB a + mB b ≤ mB (a + b) := by
  have hfin : ∀ x : Fin 6, ∀ y : Fin 6, x.1 + y.1 ≤ 5 → mB x.1 + mB y.1 ≤ mB (x.1 + y.1) := by decide
  exact hfin ⟨a, by omega⟩ ⟨b, by omega⟩ hab

theorem sum_mB_le {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℕ) (h : ∑ c ∈ s, g c ≤ 5) :
    ∑ c ∈ s, mB (g c) ≤ mB (∑ c ∈ s, g c) := by
  induction s using Finset.induction_on with
  | empty => simp [mB]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at h ⊢
    rw [Finset.sum_insert ha]
    exact le_trans (Nat.add_le_add_left (ih (by omega)) _) (mB_superadd h)

theorem arith25 {α : Type*} [DecidableEq α] (s : Finset α) (t e : α → ℕ) (hsum : ∑ c ∈ s, t c = 5)
    (hA : ∀ c ∈ s, t c ≤ 4 → e c ≤ hDsc (t c))
    (h41 : ∀ c ∈ s, ∀ c' ∈ s, c ≠ c' → t c = 4 → t c' = 1 → e c + e c' ≤ 24)
    (h32 : ∀ c ∈ s, ∀ c' ∈ s, c ≠ c' → t c = 3 → t c' = 2 → e c + e c' ≤ 24) :
    ∑ c ∈ s, e c ≤ 24 ∨ ∃ c ∈ s, t c = 5 := by
  by_cases h5 : ∃ c ∈ s, t c = 5
  · exact Or.inr h5
  left
  push Not at h5
  have ht : ∀ c ∈ s, t c ≤ 4 := fun c hc => by
    have := hsum ▸ Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) hc
    have := h5 c hc
    omega
  have h0' : hDsc 0 = 0 := rfl
  have hz : ∀ r ⊆ s, ∑ c ∈ r, t c = 0 → ∑ c ∈ r, e c = 0 := fun r hr h0 => Finset.sum_eq_zero fun c hc => by
    have htc := (Finset.sum_eq_zero_iff.1 h0) c hc
    have := hA c (hr hc) (by omega)
    rw [htc] at this
    omega
  have hpair : ∀ c0 ∈ s, ∀ k, t c0 + k = 5 → ∀ c1 ∈ s.erase c0, t c1 = k →
      ∑ c ∈ s, e c = e c0 + e c1 ∧ c0 ≠ c1 ∧ c1 ∈ s := by
    intro c0 hc0 k hk c1 hc1 ht1
    have hs1 : ∑ c ∈ s.erase c0, t c = k := by rw [← Finset.add_sum_erase s t hc0] at hsum; omega
    have hs0 : ∑ c ∈ (s.erase c0).erase c1, t c = 0 := by rw [← Finset.add_sum_erase _ t hc1] at hs1; omega
    have := hz _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hs0
    refine ⟨?_, fun h => by subst h; simp at hc1, Finset.mem_of_mem_erase hc1⟩
    rw [← Finset.add_sum_erase s e hc0, ← Finset.add_sum_erase _ e hc1]
    omega
  by_cases h4 : ∃ c ∈ s, t c = 4
  · obtain ⟨c0, hc0, ht0⟩ := h4
    have hs1 : ∑ c ∈ s.erase c0, t c = 1 := by rw [← Finset.add_sum_erase s t hc0] at hsum; omega
    obtain ⟨c1, hc1, ht1⟩ : ∃ c ∈ s.erase c0, t c ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    have ht1' : t c1 = 1 := by
      have := hs1 ▸ Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) hc1
      omega
    obtain ⟨hs, hne, hc1'⟩ := hpair c0 hc0 1 (by omega) c1 hc1 ht1'
    have := h41 c0 hc0 c1 hc1' hne ht0 ht1'
    omega
  push Not at h4
  by_cases h3 : ∃ c ∈ s, t c = 3
  · obtain ⟨c0, hc0, ht0⟩ := h3
    have hs2 : ∑ c ∈ s.erase c0, t c = 2 := by rw [← Finset.add_sum_erase s t hc0] at hsum; omega
    by_cases h2 : ∃ c ∈ s.erase c0, t c = 2
    · obtain ⟨c1, hc1, ht1⟩ := h2
      obtain ⟨hs, hne, hc1'⟩ := hpair c0 hc0 2 (by omega) c1 hc1 ht1
      have := h32 c0 hc0 c1 hc1' hne ht0 ht1
      omega
    · push Not at h2
      have he0 := hA c0 hc0 (by omega)
      rw [ht0] at he0
      have hd3 : hDsc 3 = 17 := rfl
      have hle : ∑ c ∈ s.erase c0, e c ≤ ∑ c ∈ s.erase c0, 3 * t c := Finset.sum_le_sum fun c hc => by
        have hle := hs2 ▸ Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) hc
        have := h2 c hc
        have hA' := hA c (Finset.mem_of_mem_erase hc) (by omega)
        rcases (by omega : t c = 0 ∨ t c = 1) with h | h <;> rw [h] at hA' ⊢ <;> exact le_trans hA' (by decide)
      rw [← Finset.mul_sum, hs2] at hle
      rw [← Finset.add_sum_erase s e hc0]
      omega
  · push Not at h3
    have hle : ∑ c ∈ s, e c ≤ ∑ c ∈ s, mB (t c) := Finset.sum_le_sum fun c hc => by
      have := ht c hc
      have := h3 c hc
      have := h4 c hc
      have hA' := hA c hc (by omega)
      rcases (by omega : t c = 0 ∨ t c = 1 ∨ t c = 2) with h | h | h <;> rw [h] at hA' ⊢ <;>
        exact le_trans hA' (by decide)
    have h2 := sum_mB_le s t (by omega)
    rw [hsum] at h2
    have : mB 5 = 23 := rfl
    omega

variable {V : Type*} [Fintype V]

theorem inK_le_erase' (C : Finset (Sym2 V)) (H : SimpleGraph V) (hH : ∀ a b, H.Adj a b ↔ s(a, b) ∈ C)
    (Q : Finset V) (v : V) [DecidablePred (H.Adj v)] :
    (inK C Q).card ≤ (inK C (Q.erase v)).card + (Q.filter (H.Adj v)).card := by
  refine le_trans (Finset.card_le_card (s := inK C Q)
    (t := inK C (Q.erase v) ∪ (Q.filter (H.Adj v)).image (fun w => s(v, w))) ?_)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_image_le _))
  intro z hz
  simp only [inK, Finset.mem_filter] at hz
  obtain ⟨hzC, hzQ⟩ := hz
  by_cases hv : v ∈ z
  · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
    exact Finset.mem_union_right _ (Finset.mem_image.2
      ⟨w, Finset.mem_filter.2 ⟨hzQ w (Sym2.mem_mk_right _ _), (hH v w).2 hzC⟩, rfl⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.2
      ⟨hzC, fun u hu => Finset.mem_erase.2 ⟨fun h => hv (h ▸ hu), hzQ u hu⟩⟩)

theorem pc_sum (H : SimpleGraph V) (A : Finset V) :
    K4D10M.Lad.pc H A = ∑ v ∈ A, (A.filter (H.Adj v)).card := by
  unfold K4D10M.Lad.pc
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.card_filter]

theorem inK_le_eIn (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC1 : ∀ e ∈ C, e ∈ G.edgeSet) (S : Finset V) :
    (inK C S).card ≤ K4D9R.eIn (edgeInducedGraph G C hC1) S := by
  unfold K4D9R.eIn
  refine Finset.card_le_card_of_surjOn (Sym2.map Subtype.val) (fun z hz => ?_)
  simp only [Finset.mem_coe, inK, Finset.mem_filter] at hz
  obtain ⟨hzC, hzS⟩ := hz
  revert hzC hzS
  refine Sym2.ind (fun a b => ?_) z
  intro hzC hzS
  have ha : a ∈ ((S : Finset V) : Set V) := Finset.mem_coe.2 (hzS a (Sym2.mem_mk_left _ _))
  have hb : b ∈ ((S : Finset V) : Set V) := Finset.mem_coe.2 (hzS b (Sym2.mem_mk_right _ _))
  refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
  rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact hzC

/-- an 8-set with ≥ 22 C-edges has a 7-subset with ≥ 17 (7-sparsity + handshake) -/
theorem dense8 (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC1 : ∀ e ∈ C, e ∈ G.edgeSet)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (A : Finset V) (hA : A.card = 8) (h22 : 22 ≤ (inK C A).card) : ∃ v ∈ A, 17 ≤ (inK C (A.erase v)).card := by
  by_contra hne
  push Not at hne
  have hpc := K4D10F.pc_le_two G C hC1 A
  rw [pc_sum] at hpc
  have hle : ∑ _v ∈ A, (inK C A).card ≤ ∑ v ∈ A, (16 + (A.filter ((edgeInducedGraph G C hC1).Adj v)).card) :=
    Finset.sum_le_sum fun v hv => by
      have := inK_le_erase' C (edgeInducedGraph G C hC1) (fun _ _ => Iff.rfl) A v
      have := hne v hv
      omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hA] at hle
  omega

theorem comp_eIn (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V)
    (c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent) :
    ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card ≤
      K4D9R.eIn (edgeInducedGraph G C hC.1) (cset G C hC U c) := by
  have hmem : ∀ x : c.supp, x.1.1 ∈ ((cset G C hC U c : Finset V) : Set V) := fun x =>
    Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  unfold K4D9R.eIn
  exact edges_le_of_map _ _ (fun x : c.supp => (⟨x.1.1, hmem x⟩ : ((cset G C hC U c : Finset V) : Set V)))
    (fun x y h => by simp only [Subtype.mk.injEq] at h; exact Subtype.ext (Subtype.ext h))
    (fun a b h => comp_adj G C hC U c a b h)

theorem comp_choose (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V)
    (c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent) :
    ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card ≤ c.supp.ncard.choose 2 := by
  have := ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).card_edgeFinset_le_card_choose_two
  rwa [Fintype.card_eq_nat_card, Nat.card_coe_set_eq] at this

theorem comp32 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (c c' : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent) (hne : c ≠ c')
    (h3 : c.supp.ncard / 2 = 3) (h2 : c'.supp.ncard / 2 = 2) :
    ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card +
      ((delGraph (edgeInducedGraph G C hC.1) U).induce c'.supp).edgeFinset.card ≤ 24 := by
  by_contra hlt
  push Not at hlt
  have hb := K4D9F.C07.comp_bound_sc G hC8 C hC U hsp c (by omega)
  have hb' := K4D9F.C07.comp_bound_sc G hC8 C hC U hsp c' (by omega)
  rw [h3] at hb
  rw [h2] at hb'
  have hd3 : hDsc 3 = 17 := rfl
  have hd2 : hDsc 2 = 10 := rfl
  have hch := comp_choose G C hC U c
  have hch' := comp_choose G C hC U c'
  have he := comp_eIn G C hC U c
  have he' := comp_eIn G C hC U c'
  have hS := cset_card G C hC U c
  have hS' := cset_card G C hC U c'
  have hd := cset_disj G C hC U c c' hne
  have hsc := K4D10G.Cell43.sc_of G C hC
  have hfree := K4D10G.Cell43.free_of G hC8
  rcases (by omega : c'.supp.ncard = 4 ∨ c'.supp.ncard = 5) with h' | h'
  · rw [h'] at hch'
    have : Nat.choose 4 2 = 6 := rfl
    omega
  rcases (by omega : c.supp.ncard = 6 ∨ c.supp.ncard = 7) with h | h
  · rw [h] at hch
    have : Nat.choose 6 2 = 15 := rfl
    exact K4D9R.no_k5m_k3 hsc hfree _ _ hd.symm (Or.inl ⟨hS'.trans h', by omega⟩)
      (Or.inr (Or.inr (Or.inl ⟨hS.trans h, by omega⟩)))
  · by_cases h9 : 9 ≤ ((delGraph (edgeInducedGraph G C hC.1) U).induce c'.supp).edgeFinset.card
    · exact K4D9R.no_k5m_k3 hsc hfree _ _ hd.symm (Or.inl ⟨hS'.trans h', by omega⟩)
        (Or.inr (Or.inr (Or.inr ⟨hS.trans h, by omega⟩)))
    · exact K4D9R.no_k5m_k3 hsc hfree _ _ hd (Or.inr (Or.inr ⟨hS.trans h, by omega⟩))
        (Or.inr (Or.inl ⟨hS'.trans h', by omega⟩))

end K4D9F.C25
end
