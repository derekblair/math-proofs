module

public import K4D9F.MainC
public import K4D9F.C07
public import K4D9R.PureMath

/-!
K4D9F.C16 — cell (1,6) at Δ = 9 (DESIGN_REST_NEON §10(a); native, Neon review pending). With |U| = 1 and T = 6,
`|C| ≥ 43` forces `e(H − U) ≥ 34`. Each component `c` of `H − U` with `t = ⌊|c|/2⌋` has `e_c ≤ hDsc t` for `t ≤ 5`
(K4D9F.C07.comp_bound_sc), `e_c ≤ 33` for `t = 6` (12 or 13 vertices: `usc12`/`usc13`), and two distinct components with
`t = 3` have `e_c + e_c' ≤ 33` (two 17-edge components each contain K₅ − e ⊇ K₄: `K4D9R.no_two_k4`). `arith16` turns
these into `e(H − U) ≤ 33`.
-/

@[expose] public section
namespace K4D9F.C16
open scoped Classical
open SimpleGraph KGen K4D10M K4D10F K4D10G.Cell43 K4D9M.LadSC

/-- superadditive bound for components with `t ≠ 3` -/
def nB (t : ℕ) : ℕ := [0, 3, 10, 13, 23, 30, 33].getD t 33

theorem nB_superadd {a b : ℕ} (hab : a + b ≤ 6) : nB a + nB b ≤ nB (a + b) := by
  have hfin : ∀ x : Fin 7, ∀ y : Fin 7, x.1 + y.1 ≤ 6 → nB x.1 + nB y.1 ≤ nB (x.1 + y.1) := by decide
  exact hfin ⟨a, by omega⟩ ⟨b, by omega⟩ hab

theorem hDsc_le_nB : ∀ t < 6, t ≠ 3 → hDsc t ≤ nB t := by decide

theorem sum_nB_le {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℕ) (h : ∑ c ∈ s, g c ≤ 6) :
    ∑ c ∈ s, nB (g c) ≤ nB (∑ c ∈ s, g c) := by
  induction s using Finset.induction_on with
  | empty => simp [nB]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at h ⊢
    rw [Finset.sum_insert ha]
    exact le_trans (Nat.add_le_add_left (ih (by omega)) _) (nB_superadd h)

theorem arith16 {α : Type*} [DecidableEq α] (s : Finset α) (t e : α → ℕ) (hsum : ∑ c ∈ s, t c = 6)
    (hA : ∀ c ∈ s, t c ≤ 5 → e c ≤ hDsc (t c)) (hB : ∀ c ∈ s, t c = 6 → e c ≤ 33)
    (hC : ∀ c ∈ s, ∀ c' ∈ s, c ≠ c' → t c = 3 → t c' = 3 → e c + e c' ≤ 33) : ∑ c ∈ s, e c ≤ 33 := by
  have ht6 : ∀ c ∈ s, t c ≤ 6 := fun c hc => hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc
  have hn : ∀ c ∈ s, t c ≠ 3 → e c ≤ nB (t c) := by
    intro c hc h3
    have := ht6 c hc
    rcases Nat.lt_or_ge (t c) 6 with h | h
    · exact le_trans (hA c hc (by omega)) (hDsc_le_nB _ h h3)
    · have h6 : t c = 6 := by omega
      rw [h6]; exact hB c hc h6
  have h0 : hDsc 0 = 0 := rfl
  have hd3 : hDsc 3 = 17 := rfl
  have hn3 : nB 3 = 13 := rfl
  have hn6 : nB 6 = 33 := rfl
  by_cases h3 : ∃ c ∈ s, t c = 3
  · obtain ⟨c0, hc0, ht0⟩ := h3
    rw [← Finset.add_sum_erase s e hc0]
    have hsum' : ∑ c ∈ s.erase c0, t c = 3 := by rw [← Finset.add_sum_erase s t hc0] at hsum; omega
    by_cases h3' : ∃ c ∈ s.erase c0, t c = 3
    · obtain ⟨c1, hc1, ht1⟩ := h3'
      rw [← Finset.add_sum_erase _ e hc1]
      have hsum'' : ∑ c ∈ (s.erase c0).erase c1, t c = 0 := by
        rw [← Finset.add_sum_erase _ t hc1] at hsum'; omega
      have hz : ∑ c ∈ (s.erase c0).erase c1, e c = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        have hc' : c ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
        have htc : t c = 0 := (Finset.sum_eq_zero_iff.1 hsum'') c hc
        have := hA c hc' (by omega)
        rw [htc] at this
        omega
      have hne : c0 ≠ c1 := fun h => by subst h; simp at hc1
      have := hC c0 hc0 c1 (Finset.mem_of_mem_erase hc1) hne ht0 ht1
      omega
    · push_neg at h3'
      have h1 : ∑ c ∈ s.erase c0, e c ≤ ∑ c ∈ s.erase c0, nB (t c) :=
        Finset.sum_le_sum (fun c hc => hn c (Finset.mem_of_mem_erase hc) (h3' c hc))
      have h2 := sum_nB_le (s.erase c0) t (by omega)
      rw [hsum'] at h2
      have hc0' := hA c0 hc0 (by omega)
      rw [ht0] at hc0'
      omega
  · push_neg at h3
    have h1 : ∑ c ∈ s, e c ≤ ∑ c ∈ s, nB (t c) := Finset.sum_le_sum (fun c hc => hn c hc (h3 c hc))
    have h2 := sum_nB_le s t (by omega)
    rw [hsum] at h2
    omega

theorem edges_le_of_map {X Y : Type*} [Fintype X] [Fintype Y] (J : SimpleGraph X) (K : SimpleGraph Y)
    {_ : Fintype J.edgeSet} {_ : Fintype K.edgeSet} (g : X → Y) (hg : Function.Injective g)
    (hadj : ∀ a b, J.Adj a b → K.Adj (g a) (g b)) : J.edgeFinset.card ≤ K.edgeFinset.card := by
  refine Finset.card_le_card_of_injOn (Sym2.map g) (fun z hz => ?_) (Sym2.map.injective hg).injOn
  rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at hz
  rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset]
  revert hz
  refine Sym2.ind (fun a b => ?_) z
  intro hz
  rw [Sym2.map_pair_eq, SimpleGraph.mem_edgeSet]
  exact hadj a b hz

theorem edges_le_inK {V X : Type*} [Fintype V] [Fintype X] (J : SimpleGraph X) {_ : Fintype J.edgeSet}
    (C : Finset (Sym2 V)) (f : X → V) (hf : Function.Injective f) (hadj : ∀ a b, J.Adj a b → s(f a, f b) ∈ C) :
    J.edgeFinset.card ≤ (inK C (Finset.univ.image f)).card := by
  refine Finset.card_le_card_of_injOn (Sym2.map f) (fun z hz => ?_) (Sym2.map.injective hf).injOn
  rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at hz
  rw [Finset.mem_coe]
  revert hz
  refine Sym2.ind (fun a b => ?_) z
  intro hz
  rw [Sym2.map_pair_eq]
  refine Finset.mem_filter.2 ⟨hadj a b hz, fun v hv => ?_⟩
  rcases Sym2.mem_iff.1 hv with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

variable {V : Type*} [Fintype V]

/-- the vertex set (in `V`) of a component of `H − U` -/
noncomputable def cset (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V)
    (c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent) : Finset V :=
  Finset.univ.image (fun x : c.supp => x.1.1)

theorem cset_card (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V)
    (c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent) : (cset G C hC U c).card = c.supp.ncard := by
  have hf : Function.Injective (fun x : c.supp => x.1.1) := fun x y h => Subtype.ext (Subtype.ext h)
  rw [cset, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_eq_nat_card, Nat.card_coe_set_eq]

theorem comp_adj (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V)
    (c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent) :
    ∀ a b : c.supp, ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).Adj a b → s(a.1.1, b.1.1) ∈ C :=
  fun _ _ h => (del_adj G C hC.1 U).1 (by simpa using h)

theorem comp_le_inK (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V)
    (c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent) :
    ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card ≤ (inK C (cset G C hC U c)).card :=
  edges_le_inK _ C (fun x : c.supp => x.1.1) (fun x y h => Subtype.ext (Subtype.ext h)) (comp_adj G C hC U c)

theorem comp_t6 (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V)
    (h12 : ∀ Q : Finset V, Q.card = 12 → (inK C Q).card ≤ 30) (h13 : ∀ Q : Finset V, Q.card = 13 → (inK C Q).card ≤ 33)
    (c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent) (h6 : c.supp.ncard / 2 = 6) :
    ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card ≤ 33 := by
  have h1 := comp_le_inK G C hC U c
  have hS := cset_card G C hC U c
  rcases (by omega : c.supp.ncard = 12 ∨ c.supp.ncard = 13) with h | h
  · have := h12 _ (hS.trans h); omega
  · have := h13 _ (hS.trans h); omega

theorem comp_k5m (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V)
    (c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent) (h3 : c.supp.ncard / 2 = 3)
    (h17 : 17 ≤ ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card) :
    K4D9R.K5mHyp (edgeInducedGraph G C hC.1) (cset G C hC U c) := by
  have hS := cset_card G C hC U c
  have hmem : ∀ x : c.supp, x.1.1 ∈ ((cset G C hC U c : Finset V) : Set V) := fun x =>
    Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have he : ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card ≤
      K4D9R.eIn (edgeInducedGraph G C hC.1) (cset G C hC U c) := by
    unfold K4D9R.eIn
    exact edges_le_of_map _ _ (fun x : c.supp => (⟨x.1.1, hmem x⟩ : ((cset G C hC U c : Finset V) : Set V)))
      (fun x y h => by simp only [Subtype.mk.injEq] at h; exact Subtype.ext (Subtype.ext h))
      (fun a b h => comp_adj G C hC U c a b h)
  rcases (by omega : c.supp.ncard = 6 ∨ c.supp.ncard = 7) with h | h
  · exact Or.inr (Or.inl ⟨hS.trans h, by omega⟩)
  · exact Or.inr (Or.inr ⟨hS.trans h, by omega⟩)

theorem cset_disj (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V)
    (c c' : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent) (hne : c ≠ c') :
    Disjoint (cset G C hC U c) (cset G C hC U c') := by
  refine Finset.disjoint_left.2 (fun x hx hx' => ?_)
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hx'
  have hab : b.1 = a.1 := Subtype.ext hb
  have ha := a.2
  have hb2 := b.2
  rw [hab] at hb2
  exact hne (((ConnectedComponent.mem_supp_iff _ _).1 ha).symm.trans ((ConnectedComponent.mem_supp_iff _ _).1 hb2))

theorem comp_pair (G : SimpleGraph V) (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (c c' : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent) (hne : c ≠ c')
    (h3 : c.supp.ncard / 2 = 3) (h3' : c'.supp.ncard / 2 = 3) :
    ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card +
      ((delGraph (edgeInducedGraph G C hC.1) U).induce c'.supp).edgeFinset.card ≤ 33 := by
  by_contra hlt
  push_neg at hlt
  have hb := K4D9F.C07.comp_bound_sc G hC8 C hC U hsp c (by omega)
  have hb' := K4D9F.C07.comp_bound_sc G hC8 C hC U hsp c' (by omega)
  rw [h3] at hb
  rw [h3'] at hb'
  have hd3 : hDsc 3 = 17 := rfl
  exact K4D9R.no_two_k4 (sc_of G C hC) (free_of G hC8) _ _ (cset_disj G C hC U c c' hne)
    (comp_k5m G C hC U c h3 (by omega)) (comp_k5m G C hC U c' h3' (by omega))

theorem ext_le16 (G : SimpleGraph V) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V)
    (h12 : ∀ Q : Finset V, Q.card = 12 → (inK C Q).card ≤ 30) (h13 : ∀ Q : Finset V, Q.card = 13 → (inK C Q).card ≤ 33)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U = 6)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) :
    (delGraph (edgeInducedGraph G C hC.1) U).edgeFinset.card ≤ 33 := by
  have hTs : ∑ c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent, c.supp.ncard / 2 =
      compHalfSum (edgeInducedGraph G C hC.1) U := rfl
  rw [hT] at hTs
  have hA : ∀ c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent, c.supp.ncard / 2 ≤ 5 →
      ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card ≤ hDsc (c.supp.ncard / 2) :=
    fun c h5 => K4D9F.C07.comp_bound_sc G hC8 C hC U hsp c (by omega)
  have hB : ∀ c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent, c.supp.ncard / 2 = 6 →
      ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card ≤ 33 :=
    fun c h6 => comp_t6 G C hC U h12 h13 c h6
  have hP : ∀ c c' : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent, c ≠ c' →
      c.supp.ncard / 2 = 3 → c'.supp.ncard / 2 = 3 →
      ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card +
        ((delGraph (edgeInducedGraph G C hC.1) U).induce c'.supp).edgeFinset.card ≤ 33 :=
    fun c c' hne h3 h3' => comp_pair G hC8 C hC U hsp c c' hne h3 h3'
  have h2 := arith16 Finset.univ (fun c : (delGraph (edgeInducedGraph G C hC.1) U).ConnectedComponent => c.supp.ncard / 2)
    (fun c => ((delGraph (edgeInducedGraph G C hC.1) U).induce c.supp).edgeFinset.card) hTs
    (fun c _ h => hA c h) (fun c _ h => hB c h) (fun c _ c' _ hne h h' => hP c c' hne h h')
  have h1 := card_edgeFinset_delGraph_eq_sum_components (edgeInducedGraph G C hC.1) U
  omega

end K4D9F.C16

namespace K4D9F
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **cell (1,6) at Δ = 9**, given `U_sc(12) ≤ 30` and `U_sc(13) ≤ 33` (discharged in K4D9F.C16fin) -/
theorem openCell9_16_of (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9)
    (h12 : (∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) → ∀ Q : Finset V, Q.card = 12 → (inK C Q).card ≤ 30)
    (h13 : (∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) → ∀ Q : Finset V, Q.card = 13 → (inK C Q).card ≤ 33) :
    OpenCell9 G C hC 1 6 := by
  intro U hU hT hsp _
  have h1 := card_edgeFinset_add_inducedEdges_le_delGraph G C hC.1 U 9 (fun x _ => hdeg x)
  have h2 := K4D9F.C16.ext_le16 G hC8 C hC U (fun Q hQ => by convert h12 hsp Q hQ) (fun Q hQ => by convert h13 hsp Q hQ)
    hT (fun K hK => by convert hsp K hK)
  rw [hU] at h1
  omega

end K4D9F
end
