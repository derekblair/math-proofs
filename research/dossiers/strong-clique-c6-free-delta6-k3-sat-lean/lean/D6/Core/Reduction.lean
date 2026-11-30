module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-!
# D6.Core.Reduction

Strong-clique reduction (`StrongAdj`, `IsStrongClique`, `MaxDegreeLe`, `C6Free`,
`ReducedWitness`, `ReducedWitness6`, `ReducedWitnessC6`) with active-vertex
restriction and tertiary minimum-neighborhood anchor selection.
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

def StrongAdj {V : Type*} (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ a b : V, a ∈ e₁ ∧ b ∈ e₂ ∧ (a = b ∨ G.Adj a b)

structure IsStrongClique {V : Type*} (G : SimpleGraph V) (C : Finset (Sym2 V)) (T : ℕ) : Prop where
  card_ge : T ≤ C.card
  subset_edges : ∀ e ∈ C, e ∈ G.edgeSet
  pairwise_strong : ∀ e₁ ∈ C, ∀ e₂ ∈ C, StrongAdj G e₁ e₂

def MaxDegreeLe {V : Type*} [Fintype V] (G : SimpleGraph V) (Δ : ℕ) : Prop :=
  ∀ v : V, G.degree v ≤ Δ

def C6Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ f : Fin 6 → V, Function.Injective f ∧
    ∀ i : Fin 6, G.Adj (f i) (f ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩)

lemma C6Free.comap_inj {V W : Type*} {G : SimpleGraph V} (φ : W → V)
    (hφ : Function.Injective φ) (hG : C6Free G) : C6Free (G.comap φ) := by
  rintro ⟨f, hf_inj, hf_adj⟩
  apply hG
  refine ⟨φ ∘ f, hφ.comp hf_inj, fun i => ?_⟩
  exact hf_adj i

lemma C6Free.induce {V : Type*} {G : SimpleGraph V} (S : Set V)
    (hG : C6Free G) : C6Free (G.induce S) :=
  C6Free.comap_inj Subtype.val Subtype.val_injective hG

lemma C6Free.comap_equiv {V W : Type*} {G : SimpleGraph V} (e : W ≃ V)
    (hG : C6Free G) : C6Free (G.comap e) :=
  C6Free.comap_inj e e.injective hG

lemma c6Free_cycle6 {V : Type*} {G : SimpleGraph V} (hC6 : C6Free G)
    {v0 v1 v2 v3 v4 v5 : V}
    (h01ne : v0 ≠ v1) (h02ne : v0 ≠ v2) (h03ne : v0 ≠ v3) (h04ne : v0 ≠ v4) (h05ne : v0 ≠ v5)
    (h12ne : v1 ≠ v2) (h13ne : v1 ≠ v3) (h14ne : v1 ≠ v4) (h15ne : v1 ≠ v5)
    (h23ne : v2 ≠ v3) (h24ne : v2 ≠ v4) (h25ne : v2 ≠ v5)
    (h34ne : v3 ≠ v4) (h35ne : v3 ≠ v5) (h45ne : v4 ≠ v5)
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h50 : G.Adj v5 v0) : False := by
  let f : Fin 6 → V
    | ⟨0, _⟩ => v0
    | ⟨1, _⟩ => v1
    | ⟨2, _⟩ => v2
    | ⟨3, _⟩ => v3
    | ⟨4, _⟩ => v4
    | ⟨5, _⟩ => v5
  apply hC6
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij <;>
      first | rfl | exact absurd hij h01ne | exact absurd hij h02ne | exact absurd hij h03ne |
        exact absurd hij h04ne | exact absurd hij h05ne | exact absurd hij.symm h01ne |
        exact absurd hij h12ne | exact absurd hij h13ne | exact absurd hij h14ne |
        exact absurd hij h15ne | exact absurd hij.symm h02ne | exact absurd hij.symm h12ne |
        exact absurd hij h23ne | exact absurd hij h24ne | exact absurd hij h25ne |
        exact absurd hij.symm h03ne | exact absurd hij.symm h13ne | exact absurd hij.symm h23ne |
        exact absurd hij h34ne | exact absurd hij h35ne | exact absurd hij.symm h04ne |
        exact absurd hij.symm h14ne | exact absurd hij.symm h24ne | exact absurd hij.symm h34ne |
        exact absurd hij h45ne | exact absurd hij.symm h05ne | exact absurd hij.symm h15ne |
        exact absurd hij.symm h25ne | exact absurd hij.symm h35ne | exact absurd hij.symm h45ne
  · intro i
    fin_cases i
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h50

noncomputable def edgeClosedNbhd {V : Type*} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    Finset V :=
  Finset.univ.filter fun w => ∃ x ∈ e, w = x ∨ G.Adj x w

noncomputable def cliqueDeg {V : Type*} (C : Finset (Sym2 V)) (u : V) : ℕ :=
  (C.filter fun e => u ∈ e).card

noncomputable def edgeSigmaC {V : Type*} [Fintype V] (C : Finset (Sym2 V)) (e : Sym2 V) : ℕ :=
  (Finset.univ.filter fun w : V => w ∈ e).sum (cliqueDeg C)

structure ReducedWitness (Δ T : ℕ) where
  n' : ℕ
  r₀ : ℕ
  G' : SimpleGraph (Fin n')
  C' : Finset (Sym2 (Fin n'))
  hr₀_ge : 2 ≤ r₀
  hr₀_le_n' : r₀ ≤ n'
  hr₀_le_two_Δ : r₀ ≤ 2 * Δ
  hT_tight : T ≤ Δ * (r₀ - 2) + 1
  hT_bound : T ≤ (Δ - 1) * r₀ + 1
  hn'_bound : n' ≤ r₀ + (Δ - 1) * (r₀ - 2)
  hhandshaking : 2 * T ≤ n' * Δ
  hmaxDeg : MaxDegreeLe G' Δ
  hclique : IsStrongClique G' C' T
  hseed_mem : s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈ C'
  hR₀_in : ∀ v : Fin n', 2 ≤ v.1 → v.1 < r₀ →
    G'.Adj ⟨0, by omega⟩ v ∨ G'.Adj ⟨1, by omega⟩ v
  hR₀_out : ∀ v : Fin n', r₀ ≤ v.1 →
    ¬ G'.Adj ⟨0, by omega⟩ v ∧ ¬ G'.Adj ⟨1, by omega⟩ v
  hall_meet_R₀ : ∀ e ∈ C', ∃ u ∈ e, u.1 < r₀
  hvertex_min : ∀ v : Fin n', ∃ e ∈ C', v ∈ e
  houtside_to_S : ∀ o : Fin n', r₀ ≤ o.1 →
    ∃ s : Fin n', 2 ≤ s.1 ∧ s.1 < r₀ ∧ s(s, o) ∈ C'
  hmin_nbhd : ∀ u v : Fin n', s(u, v) ∈ C' →
    r₀ ≤ (G'.neighborFinset u ∪ G'.neighborFinset v).card

structure ReducedWitness6 (Δ T : ℕ) extends ReducedWitness Δ T where
  hmax_sigmaC : ∀ u v : Fin n', s(u, v) ∈ C' →
    (G'.neighborFinset u ∪ G'.neighborFinset v).card = r₀ →
    cliqueDeg C' u + cliqueDeg C' v ≤
      cliqueDeg C' ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩ +
      cliqueDeg C' ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
  hseed_orient :
    cliqueDeg C' ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩ ≤
    cliqueDeg C' ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩

structure ReducedWitnessC6 (Δ T : ℕ) extends ReducedWitness6 Δ T where
  hC6 : C6Free G'

lemma sym2_exists_pair {V : Type*} (e : Sym2 V) : ∃ u v : V, e = s(u, v) := by
  induction e using Sym2.ind with
  | _ u v => exact ⟨u, v, rfl⟩

lemma edgeClosedNbhd_eq_union {V : Type*} [Fintype V]
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    edgeClosedNbhd G s(u, v) = G.neighborFinset u ∪ G.neighborFinset v := by
  ext w
  simp only [edgeClosedNbhd, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, SimpleGraph.mem_neighborFinset, Sym2.mem_iff]
  constructor
  · rintro ⟨x, rfl | rfl, rfl | h⟩
    · exact Or.inr huv.symm
    · exact Or.inl h
    · exact Or.inl huv
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨u, Or.inl rfl, Or.inr h⟩
    · exact ⟨v, Or.inr rfl, Or.inr h⟩

lemma defect_bound_of_union_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) {Δ r₀ : ℕ} (hΔ : MaxDegreeLe G Δ) {u v : V}
    (hr : r₀ ≤ (G.neighborFinset u ∪ G.neighborFinset v).card) :
    (Δ - G.degree u) + (Δ - G.degree v) + (G.neighborFinset u ∩ G.neighborFinset v).card ≤
      2 * Δ - r₀ := by
  have hu := hΔ u
  have hv := hΔ v
  have hie := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hie
  omega

lemma degree_comap_equiv {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (e : V ≃ W) (w : W)
    [Fintype ((G.comap e.symm).neighborSet w)] [Fintype (G.neighborSet (e.symm w))] :
    (G.comap e.symm).degree w = G.degree (e.symm w) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    exact hx
  · intro _ _ _ _ h
    exact e.symm.injective h
  · intro y hy
    refine ⟨e y, ?_, e.symm_apply_apply y⟩
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    simpa [SimpleGraph.comap_adj] using hy

lemma card_union_neighborFinset_comap_equiv {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (e : V ≃ W) (u v : W) :
    ((G.comap e.symm).neighborFinset u ∪ (G.comap e.symm).neighborFinset v).card =
      (G.neighborFinset (e.symm u) ∪ G.neighborFinset (e.symm v)).card := by
  refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj] at hx ⊢
    exact hx
  · intro _ _ _ _ h
    exact e.symm.injective h
  · intro y hy
    refine ⟨e y, ?_, e.symm_apply_apply y⟩
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
      Equiv.symm_apply_apply] at hy ⊢
    exact hy

lemma edgeSigmaC_pair {V : Type*} [Fintype V]
    (C : Finset (Sym2 V)) {u v : V} (huv : u ≠ v) :
    edgeSigmaC C s(u, v) = cliqueDeg C u + cliqueDeg C v := by
  unfold edgeSigmaC
  have hset : (Finset.univ.filter fun w : V => w ∈ s(u, v)) = ({u, v} : Finset V) := by
    ext w
    simp [Sym2.mem_iff]
  rw [hset, Finset.sum_pair huv]

lemma cliqueDeg_image_equiv {V W : Type*}
    (C : Finset (Sym2 V)) (φ : V ≃ W) (w : W) :
    cliqueDeg (C.image (Sym2.map φ)) w = cliqueDeg C (φ.symm w) := by
  unfold cliqueDeg
  refine Finset.card_bij (fun e _ => Sym2.map φ.symm e) ?_ ?_ ?_
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heC, hw⟩
    rcases Finset.mem_image.mp heC with ⟨e₁, he₁, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · convert he₁ using 1
      induction e₁ using Sym2.ind with
      | _ x y => simp
    · rw [Sym2.mem_map] at hw
      rcases hw with ⟨x, hx, rfl⟩
      simpa using hx
  · intro _ _ _ _ h
    exact Sym2.map.injective φ.symm.injective h
  · intro e₁ he₁
    rcases Finset.mem_filter.mp he₁ with ⟨he₁C, hφ⟩
    refine ⟨Sym2.map φ e₁, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e₁, he₁C, rfl⟩, ?_⟩, ?_⟩
    · exact Sym2.mem_map.mpr ⟨φ.symm w, hφ, φ.apply_symm_apply w⟩
    · induction e₁ using Sym2.ind with
      | _ x y => simp

private noncomputable def pairEquivFin2 {α : Type*} {a b : α} (hab : a ≠ b) :
    ({a, b} : Finset α) ≃ Fin 2 where
  toFun x := if x.1 = a then ⟨0, by omega⟩ else ⟨1, by omega⟩
  invFun x :=
    match x with
    | ⟨0, _⟩ => ⟨a, by simp⟩
    | ⟨1, _⟩ => ⟨b, by simp⟩
    | ⟨k + 2, hk⟩ => absurd hk (by omega)
  left_inv := by
    rintro ⟨x, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp
    · simp [hab.symm]
  right_inv := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ => simp
    | 1, _ => simp [hab.symm]
    | k + 2, hk => omega

private noncomputable def partitionEquiv {V : Type*} [Fintype V]
    (R₀ : Finset V) {u₀ v₀ : V} (huv : u₀ ≠ v₀) (hu : u₀ ∈ R₀) (hv : v₀ ∈ R₀) :
    V ≃ Fin (2 + (R₀ \ {u₀, v₀}).card + (Finset.univ \ R₀).card) :=
  let eP : ({u₀, v₀} : Finset V) ≃ Fin 2 := pairEquivFin2 huv
  let eS : (R₀ \ {u₀, v₀} : Finset V) ≃ Fin (R₀ \ {u₀, v₀}).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (R₀ \ {u₀, v₀}))
  let eO : (Finset.univ \ R₀ : Finset V) ≃ Fin (Finset.univ \ R₀).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (Finset.univ \ R₀))
  { toFun := fun x =>
      if hxP : x ∈ ({u₀, v₀} : Finset V) then ⟨(eP ⟨x, hxP⟩).1, by omega⟩
      else if hxS : x ∈ R₀ \ {u₀, v₀} then ⟨2 + (eS ⟨x, hxS⟩).1, by omega⟩
      else
        have hxO : x ∈ Finset.univ \ R₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxR =>
          hxS (Finset.mem_sdiff.mpr ⟨hxR, hxP⟩)⟩
        ⟨2 + (R₀ \ {u₀, v₀}).card + (eO ⟨x, hxO⟩).1, by omega⟩
    invFun := fun i =>
      if h2 : i.1 < 2 then (eP.symm ⟨i.1, h2⟩).1
      else if hR : i.1 < 2 + (R₀ \ {u₀, v₀}).card then (eS.symm ⟨i.1 - 2, by omega⟩).1
      else (eO.symm ⟨i.1 - (2 + (R₀ \ {u₀, v₀}).card), by omega⟩).1
    left_inv := fun x => by
      by_cases hxP : x ∈ ({u₀, v₀} : Finset V)
      · simp only [dif_pos hxP, Fin.isLt, dif_pos]
        exact congrArg Subtype.val (eP.left_inv ⟨x, hxP⟩)
      · by_cases hxS : x ∈ R₀ \ {u₀, v₀}
        · have hnot2 : ¬ 2 + (eS ⟨x, hxS⟩).1 < 2 := by omega
          have hltR : 2 + (eS ⟨x, hxS⟩).1 < 2 + (R₀ \ {u₀, v₀}).card := by omega
          simp only [dif_neg hxP, dif_pos hxS, dif_neg hnot2, dif_pos hltR]
          have hsub : 2 + (eS ⟨x, hxS⟩).1 - 2 = (eS ⟨x, hxS⟩).1 := by omega
          simp only [hsub, Fin.eta]
          exact congrArg Subtype.val (eS.left_inv ⟨x, hxS⟩)
        · have hxO : x ∈ Finset.univ \ R₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxR =>
            hxS (Finset.mem_sdiff.mpr ⟨hxR, hxP⟩)⟩
          have hnot2 : ¬ 2 + (R₀ \ {u₀, v₀}).card + (eO ⟨x, hxO⟩).1 < 2 := by omega
          have hnotR : ¬ 2 + (R₀ \ {u₀, v₀}).card + (eO ⟨x, hxO⟩).1 <
              2 + (R₀ \ {u₀, v₀}).card := by omega
          simp only [dif_neg hxP, dif_neg hxS, dif_neg hnot2, dif_neg hnotR]
          have hsub : 2 + (R₀ \ {u₀, v₀}).card + (eO ⟨x, hxO⟩).1 -
              (2 + (R₀ \ {u₀, v₀}).card) = (eO ⟨x, hxO⟩).1 := by omega
          simp only [hsub, Fin.eta]
          exact congrArg Subtype.val (eO.left_inv ⟨x, hxO⟩)
    right_inv := fun i => by
      by_cases h2 : i.1 < 2
      · have hmem : (eP.symm ⟨i.1, h2⟩).1 ∈ ({u₀, v₀} : Finset V) := (eP.symm ⟨i.1, h2⟩).2
        simp only [dif_pos h2, dif_pos hmem, Subtype.coe_eta, eP.apply_symm_apply]
      · by_cases hR : i.1 < 2 + (R₀ \ {u₀, v₀}).card
        · have hmemS : (eS.symm ⟨i.1 - 2, by omega⟩).1 ∈ R₀ \ {u₀, v₀} :=
            (eS.symm ⟨i.1 - 2, by omega⟩).2
          have hnotP : (eS.symm ⟨i.1 - 2, by omega⟩).1 ∉ ({u₀, v₀} : Finset V) :=
            (Finset.mem_sdiff.mp hmemS).2
          simp only [dif_neg h2, dif_pos hR, dif_neg hnotP, dif_pos hmemS,
            Subtype.coe_eta, eS.apply_symm_apply]
          ext; dsimp; omega
        · have hmemO : (eO.symm ⟨i.1 - (2 + (R₀ \ {u₀, v₀}).card), by omega⟩).1 ∈
              Finset.univ \ R₀ :=
            (eO.symm ⟨i.1 - (2 + (R₀ \ {u₀, v₀}).card), by omega⟩).2
          have hnotR : (eO.symm ⟨i.1 - (2 + (R₀ \ {u₀, v₀}).card), by omega⟩).1 ∉ R₀ :=
            (Finset.mem_sdiff.mp hmemO).2
          have hnotP : (eO.symm ⟨i.1 - (2 + (R₀ \ {u₀, v₀}).card), by omega⟩).1 ∉
              ({u₀, v₀} : Finset V) := fun hxP =>
            hnotR (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩ hxP)
          have hnotS : (eO.symm ⟨i.1 - (2 + (R₀ \ {u₀, v₀}).card), by omega⟩).1 ∉
              R₀ \ {u₀, v₀} := fun hxS =>
            hnotR (Finset.mem_sdiff.mp hxS).1
          simp only [dif_neg h2, dif_neg hR, dif_neg hnotP, dif_neg hnotS,
            Subtype.coe_eta, eO.apply_symm_apply]
          ext; dsimp; omega }

private lemma partitionEquiv_a {V : Type*} [Fintype V]
    (R₀ : Finset V) {u₀ v₀ : V} (huv : u₀ ≠ v₀) (hu : u₀ ∈ R₀) (hv : v₀ ∈ R₀) :
    (partitionEquiv R₀ huv hu hv u₀).1 = 0 := by
  have hmem : u₀ ∈ ({u₀, v₀} : Finset V) := by simp
  simp [partitionEquiv, pairEquivFin2]

private lemma partitionEquiv_b {V : Type*} [Fintype V]
    (R₀ : Finset V) {u₀ v₀ : V} (huv : u₀ ≠ v₀) (hu : u₀ ∈ R₀) (hv : v₀ ∈ R₀) :
    (partitionEquiv R₀ huv hu hv v₀).1 = 1 := by
  have hmem : v₀ ∈ ({u₀, v₀} : Finset V) := by simp
  simp [partitionEquiv, pairEquivFin2, huv.symm]

private lemma partitionEquiv_lt_r0_iff {V : Type*} [Fintype V]
    (R₀ : Finset V) {u₀ v₀ : V} (huv : u₀ ≠ v₀) (hu : u₀ ∈ R₀) (hv : v₀ ∈ R₀) (x : V) :
    (partitionEquiv R₀ huv hu hv x).1 < 2 + (R₀ \ {u₀, v₀}).card ↔ x ∈ R₀ := by
  have hPsub : ({u₀, v₀} : Finset V) ⊆ R₀ :=
    Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
  by_cases hxP : x ∈ ({u₀, v₀} : Finset V)
  · have hxR : x ∈ R₀ := hPsub hxP
    have hlt2 : (pairEquivFin2 huv ⟨x, hxP⟩).1 < 2 := (pairEquivFin2 huv ⟨x, hxP⟩).isLt
    simp only [partitionEquiv, Equiv.coe_fn_mk, dif_pos hxP]
    exact ⟨fun _ => hxR, fun _ => by omega⟩
  · by_cases hxS : x ∈ R₀ \ {u₀, v₀}
    · have hxR : x ∈ R₀ := (Finset.mem_sdiff.mp hxS).1
      have hltS : (Fintype.equivFinOfCardEq (Fintype.card_coe (R₀ \ {u₀, v₀})) ⟨x, hxS⟩).1 <
          (R₀ \ {u₀, v₀}).card :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe (R₀ \ {u₀, v₀})) ⟨x, hxS⟩).isLt
      simp only [partitionEquiv, Equiv.coe_fn_mk, dif_neg hxP, dif_pos hxS]
      exact ⟨fun _ => hxR, fun _ => by omega⟩
    · have hxR : x ∉ R₀ := fun h => hxS (Finset.mem_sdiff.mpr ⟨h, hxP⟩)
      simp only [partitionEquiv, Equiv.coe_fn_mk, dif_neg hxP, dif_neg hxS]
      constructor
      · intro hlt; omega
      · intro h; exact absurd h hxR

private lemma layout_n_bound {n' r₀ Δ T : ℕ}
    (G' : SimpleGraph (Fin n')) (C' : Finset (Sym2 (Fin n')))
    (hr₀_ge : 2 ≤ r₀) (hr₀_le : r₀ ≤ n')
    (hmaxDeg : MaxDegreeLe G' Δ)
    (hclique : IsStrongClique G' C' T)
    (hR₀_in : ∀ v : Fin n', 2 ≤ v.1 → v.1 < r₀ →
      G'.Adj ⟨0, by omega⟩ v ∨ G'.Adj ⟨1, by omega⟩ v)
    (houtside_to_S : ∀ o : Fin n', r₀ ≤ o.1 →
      ∃ s : Fin n', 2 ≤ s.1 ∧ s.1 < r₀ ∧ s(s, o) ∈ C') :
    n' ≤ r₀ + (Δ - 1) * (r₀ - 2) := by
  let S : Finset (Fin n') := Finset.univ.filter fun s => 2 ≤ s.1 ∧ s.1 < r₀
  let O : Finset (Fin n') := Finset.univ.filter fun o => r₀ ≤ o.1
  have hS_card : S.card = r₀ - 2 := by
    have hinj : (Finset.Ico 2 r₀).image (fun i =>
        if h : i < n' then ⟨i, h⟩ else ⟨0, by omega⟩) = S := by
      ext v
      simp only [S, Finset.mem_image, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hlt : i < n' := by omega
        simp [hlt, hi]
      · rintro ⟨h1, h2⟩
        exact ⟨v.1, ⟨h1, h2⟩, by simp [v.isLt]⟩
    rw [← hinj, Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
      have ha' : a < n' := by omega
      have hb' : b < n' := by omega
      simp only [dif_pos ha', dif_pos hb', Fin.mk.injEq] at hab
      exact hab
  have hO_card : O.card = n' - r₀ := by
    have hinj : (Finset.Ico r₀ n').image (fun i =>
        if h : i < n' then ⟨i, h⟩ else ⟨0, by omega⟩) = O := by
      ext v
      simp only [O, Finset.mem_image, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp [hi.2, hi.1]
      · intro hv
        exact ⟨v.1, ⟨hv, v.isLt⟩, by simp [v.isLt]⟩
    rw [← hinj, Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
      simp only [dif_pos ha.2, dif_pos hb.2, Fin.mk.injEq] at hab
      exact hab
  have hO_sub : O ⊆ S.biUnion (fun s => (G'.neighborFinset s).filter fun o => r₀ ≤ o.1) := by
    intro o ho
    have ho_ge : r₀ ≤ o.1 := (Finset.mem_filter.mp ho).2
    rcases houtside_to_S o ho_ge with ⟨s, hs2, hsr0, hso⟩
    have hadj : G'.Adj s o := (G'.mem_edgeSet).mp (hclique.subset_edges _ hso)
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs2, hsr0⟩,
      Finset.mem_filter.mpr ⟨(G'.mem_neighborFinset s o).mpr hadj, ho_ge⟩⟩
  have hcard_le : O.card ≤ ∑ s ∈ S, ((G'.neighborFinset s).filter fun o => r₀ ≤ o.1).card :=
    (Finset.card_le_card hO_sub).trans Finset.card_biUnion_le
  have hsum_le : ∑ s ∈ S, ((G'.neighborFinset s).filter fun o => r₀ ≤ o.1).card ≤
      ∑ _s ∈ S, (Δ - 1) := by
    refine Finset.sum_le_sum fun s hs => ?_
    obtain ⟨hs2, hsr0⟩ := (Finset.mem_filter.mp hs).2
    let f : Fin n' := if G'.Adj ⟨0, by omega⟩ s then ⟨0, by omega⟩ else ⟨1, by omega⟩
    have hf_in : f ∈ G'.neighborFinset s := by
      rcases hR₀_in s hs2 hsr0 with h0 | h1
      · simp [f, h0, SimpleGraph.mem_neighborFinset, h0.symm]
      · have h0or1 : G'.Adj ⟨0, by omega⟩ s ∨ G'.Adj ⟨1, by omega⟩ s := Or.inr h1
        dsimp [f]
        split_ifs with h0
        · exact (G'.mem_neighborFinset s _).mpr h0.symm
        · exact (G'.mem_neighborFinset s _).mpr h1.symm
    have hf_lt : f.1 < r₀ := by
      dsimp [f]; split_ifs <;> simp <;> omega
    have hdisj : (G'.neighborFinset s).filter (fun o => r₀ ≤ o.1) ⊆
        (G'.neighborFinset s).erase f := by
      intro o ho
      rw [Finset.mem_filter] at ho
      rw [Finset.mem_erase]
      refine ⟨fun heq => by subst heq; omega, ho.1⟩
    have hle := (Finset.card_le_card hdisj).trans_eq (Finset.card_erase_of_mem hf_in)
    have hdeg := hmaxDeg s
    rw [G'.card_neighborFinset_eq_degree] at hle
    omega
  rw [Finset.sum_const, smul_eq_mul, hS_card] at hsum_le
  have hfin : n' - r₀ ≤ (Δ - 1) * (r₀ - 2) := by
    rw [← hO_card]
    calc O.card ≤ (r₀ - 2) * (Δ - 1) := hcard_le.trans hsum_le
      _ = (Δ - 1) * (r₀ - 2) := Nat.mul_comm _ _
  omega

private lemma layout_T_tight {n' r₀ Δ T : ℕ}
    (G' : SimpleGraph (Fin n')) (C' : Finset (Sym2 (Fin n')))
    (hr₀_ge : 2 ≤ r₀) (hr₀_le : r₀ ≤ n')
    (hmaxDeg : MaxDegreeLe G' Δ)
    (hclique : IsStrongClique G' C' T)
    (hseed_mem : s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈ C')
    (hR₀_out : ∀ v : Fin n', r₀ ≤ v.1 →
      ¬ G'.Adj ⟨0, by omega⟩ v ∧ ¬ G'.Adj ⟨1, by omega⟩ v)
    (hall_meet_R₀ : ∀ e ∈ C', ∃ u ∈ e, u.1 < r₀) :
    T ≤ Δ * (r₀ - 2) + 1 := by
  let S : Finset (Fin n') := Finset.univ.filter fun s => 2 ≤ s.1 ∧ s.1 < r₀
  have hS_card : S.card = r₀ - 2 := by
    have hinj : (Finset.Ico 2 r₀).image (fun i =>
        if h : i < n' then ⟨i, h⟩ else ⟨0, by omega⟩) = S := by
      ext v
      simp only [S, Finset.mem_image, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hlt : i < n' := by omega
        simp [hlt, hi]
      · rintro ⟨h1, h2⟩
        exact ⟨v.1, ⟨h1, h2⟩, by simp [v.isLt]⟩
    rw [← hinj, Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
      have ha' : a < n' := by omega
      have hb' : b < n' := by omega
      simp only [dif_pos ha', dif_pos hb', Fin.mk.injEq] at hab
      exact hab
  have hC_sub : C' ⊆ insert s(⟨0, by omega⟩, ⟨1, by omega⟩)
      (S.biUnion fun s => C'.filter fun e => s ∈ e) := by
    intro e he
    rcases hall_meet_R₀ e he with ⟨u, hue, hu⟩
    by_cases hu2 : 2 ≤ u.1
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu2, hu⟩,
          Finset.mem_filter.mpr ⟨he, hue⟩⟩)
    · induction e using Sym2.ind with
      | _ a b =>
        have hadj : G'.Adj a b := (G'.mem_edgeSet).mp (hclique.subset_edges _ he)
        have ha_ne_b : a ≠ b := G'.ne_of_adj hadj
        simp only [Sym2.mem_iff] at hue
        have hc01 : ∀ x y : Fin n', G'.Adj x y → x.1 < 2 →
            y.1 < r₀ := by
          intro x y hxy hx2
          by_contra hge
          have hge' : r₀ ≤ y.1 := by omega
          have hno := hR₀_out y hge'
          have hcases : x.1 = 0 ∨ x.1 = 1 := by omega
          rcases hcases with hx0 | hx1
          · have hxe : x = ⟨0, by omega⟩ := Fin.ext hx0
            have hys := hxy.symm
            rw [hxe] at hys
            exact hno.1 hys.symm
          · have hxe : x = ⟨1, by omega⟩ := Fin.ext hx1
            have hys := hxy.symm
            rw [hxe] at hys
            exact hno.2 hys.symm
        by_cases hS_hit : ∃ v ∈ s(a, b), 2 ≤ v.1 ∧ v.1 < r₀
        · rcases hS_hit with ⟨v, hv_mem, hv2, hvr0⟩
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2, hvr0⟩,
              Finset.mem_filter.mpr ⟨he, hv_mem⟩⟩)
        · push Not at hS_hit
          have ha_lt : a.1 < 2 := by
            rcases hue with hua | hub
            · rw [← hua]; omega
            · have hb2 : b.1 < 2 := by rw [← hub]; omega
              have har : a.1 < r₀ := hc01 b a hadj.symm hb2
              by_contra ha2
              have hge_a := hS_hit a (Sym2.mem_mk_left a b) (by omega)
              omega
          have hb_lt : b.1 < 2 := by
            rcases hue with hua | hub
            · have ha2 : a.1 < 2 := by rw [← hua]; omega
              have hbr : b.1 < r₀ := hc01 a b hadj ha2
              by_contra hb2
              have hge_b := hS_hit b (Sym2.mem_mk_right a b) (by omega)
              omega
            · rw [← hub]; omega
          have he_seed : s(a, b) = s(⟨0, by omega⟩, ⟨1, by omega⟩) := by
            have hab_ne : a.1 ≠ b.1 := fun h => ha_ne_b (Fin.ext h)
            have ha01 : a.1 = 0 ∨ a.1 = 1 := by omega
            have hb01 : b.1 = 0 ∨ b.1 = 1 := by omega
            rcases ha01 with ha0 | ha1 <;> rcases hb01 with hb0 | hb1
            · exact absurd (ha0.trans hb0.symm) hab_ne
            · rw [show a = ⟨0, by omega⟩ from Fin.ext ha0, show b = ⟨1, by omega⟩ from Fin.ext hb1]
            · rw [show a = ⟨1, by omega⟩ from Fin.ext ha1, show b = ⟨0, by omega⟩ from Fin.ext hb0,
                Sym2.eq_swap]
            · exact absurd (ha1.trans hb1.symm) hab_ne
          rw [he_seed]
          exact Finset.mem_insert_self _ _
  have hcard_ins : (insert s(⟨0, by omega⟩, ⟨1, by omega⟩)
      (S.biUnion fun s => C'.filter fun e => s ∈ e)).card ≤
      1 + ∑ s ∈ S, (C'.filter fun e => s ∈ e).card := by
    have h1 := Finset.card_insert_le s(⟨0, by omega⟩, ⟨1, by omega⟩)
      (S.biUnion fun s => C'.filter fun e => s ∈ e)
    have h2 : (S.biUnion fun s => C'.filter fun e => s ∈ e).card ≤
        ∑ s ∈ S, (C'.filter fun e => s ∈ e).card := Finset.card_biUnion_le
    omega
  have hcard : C'.card ≤ 1 + ∑ s ∈ S, (C'.filter fun e => s ∈ e).card :=
    (Finset.card_le_card hC_sub).trans hcard_ins
  have hsum : ∑ s ∈ S, (C'.filter fun e => s ∈ e).card ≤ ∑ _s ∈ S, Δ := by
    refine Finset.sum_le_sum fun s hs => ?_
    have hsub : C'.filter (fun e => s ∈ e) ⊆ (G'.neighborFinset s).image (fun w => s(s, w)) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heC, hse⟩
      have hedge : e ∈ G'.edgeSet := hclique.subset_edges e heC
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : G'.Adj x y := (G'.mem_edgeSet).mp hedge
        simp only [Sym2.mem_iff] at hse
        rcases hse with hsx | hsy
        · rw [← hsx] at hadj ⊢
          exact Finset.mem_image.mpr ⟨y, (G'.mem_neighborFinset s y).mpr hadj, rfl⟩
        · rw [← hsy] at hadj ⊢
          exact Finset.mem_image.mpr ⟨x, (G'.mem_neighborFinset s x).mpr hadj.symm, Sym2.eq_swap⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [G'.card_neighborFinset_eq_degree] at hle
    exact hle.trans (hmaxDeg s)
  rw [Finset.sum_const, smul_eq_mul, hS_card, Nat.mul_comm] at hsum
  have hT_card := hclique.card_ge
  omega

private lemma layout_T_bound {Δ r₀ T : ℕ} (_hΔ : 1 ≤ Δ) (_hr₀_ge : 2 ≤ r₀)
    (hr₀_le : r₀ ≤ 2 * Δ) (ht : T ≤ Δ * (r₀ - 2) + 1) :
    T ≤ (Δ - 1) * r₀ + 1 := by
  have h1 : Δ * (r₀ - 2) = Δ * r₀ - Δ * 2 := Nat.mul_sub_left_distrib Δ r₀ 2
  have h2 : (Δ - 1) * r₀ = Δ * r₀ - 1 * r₀ := Nat.mul_sub_right_distrib Δ 1 r₀
  omega

private lemma layout_handshaking {n' Δ T : ℕ}
    (G' : SimpleGraph (Fin n')) (C' : Finset (Sym2 (Fin n')))
    (hmaxDeg : MaxDegreeLe G' Δ) (hclique : IsStrongClique G' C' T) :
    2 * T ≤ n' * Δ := by
  have hsub : C' ⊆ G'.edgeFinset := fun e he => (G'.mem_edgeFinset).mpr (hclique.subset_edges e he)
  have h2C : 2 * C'.card ≤ 2 * G'.edgeFinset.card := Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)
  have hhs := G'.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin n', G'.degree v ≤ ∑ _v : Fin n', Δ :=
    Finset.sum_le_sum fun v _ => hmaxDeg v
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum
  have hT_card := hclique.card_ge
  omega

private theorem reduction6_from_active_inv
    (P : ∀ {W : Type}, SimpleGraph W → Prop)
    (hP_comap : ∀ {W₁ W₂ : Type} {H : SimpleGraph W₁} (e : W₁ ≃ W₂), P H → P (H.comap e.symm))
    {V : Type} [Fintype V] {Δ T : ℕ} (hT : 1 ≤ T)
    (G₁ : SimpleGraph V) (hG₁_deg : MaxDegreeLe G₁ Δ)
    (C₁ : Finset (Sym2 V)) (hC₁_clique : IsStrongClique G₁ C₁ T)
    (hV_min : ∀ v : V, ∃ e ∈ C₁, v ∈ e) (hPG₁ : P G₁) :
    ∃ w : ReducedWitness6 Δ T, P w.G' := by
  have hC₁_nonempty : C₁.Nonempty := Finset.card_pos.mp (by have := hC₁_clique.card_ge; omega)
  obtain ⟨e_min, he_min_mem, he_min⟩ :=
    Finset.exists_min_image C₁ (fun e => (edgeClosedNbhd G₁ e).card) hC₁_nonempty
  let C_min : Finset (Sym2 V) :=
    C₁.filter fun e => (edgeClosedNbhd G₁ e).card = (edgeClosedNbhd G₁ e_min).card
  have hC_min_nonempty : C_min.Nonempty := ⟨e_min, Finset.mem_filter.mpr ⟨he_min_mem, rfl⟩⟩
  obtain ⟨e₀, he₀_min_mem, he₀_max⟩ :=
    Finset.exists_max_image C_min (edgeSigmaC C₁) hC_min_nonempty
  have he₀_mem : e₀ ∈ C₁ := (Finset.mem_filter.mp he₀_min_mem).1
  have he₀_card : (edgeClosedNbhd G₁ e₀).card = (edgeClosedNbhd G₁ e_min).card :=
    (Finset.mem_filter.mp he₀_min_mem).2
  have he₀_min : ∀ e ∈ C₁, (edgeClosedNbhd G₁ e₀).card ≤ (edgeClosedNbhd G₁ e).card := by
    intro e he; rw [he₀_card]; exact he_min e he
  obtain ⟨u₁, v₁, he₀_eq⟩ := sym2_exists_pair e₀
  let u₀ : V := if cliqueDeg C₁ v₁ ≤ cliqueDeg C₁ u₁ then u₁ else v₁
  let v₀ : V := if cliqueDeg C₁ v₁ ≤ cliqueDeg C₁ u₁ then v₁ else u₁
  have hpair_eq : s(u₀, v₀) = e₀ := by
    dsimp [u₀, v₀]; split_ifs
    · exact he₀_eq.symm
    · exact Sym2.eq_swap.trans he₀_eq.symm
  have hdeg_orient : cliqueDeg C₁ v₀ ≤ cliqueDeg C₁ u₀ := by
    dsimp [u₀, v₀]; split_ifs with h
    · exact h
    · omega
  have he₀_mem' : s(u₀, v₀) ∈ C₁ := hpair_eq.symm ▸ he₀_mem
  have hu₀v₀ : G₁.Adj u₀ v₀ := (G₁.mem_edgeSet).mp (hC₁_clique.subset_edges _ he₀_mem')
  have hu₀_ne_v₀ : u₀ ≠ v₀ := G₁.ne_of_adj hu₀v₀
  let R₀ : Finset V := G₁.neighborFinset u₀ ∪ G₁.neighborFinset v₀
  have hu₀_mem_R₀ : u₀ ∈ R₀ :=
    Finset.mem_union_right _ ((G₁.mem_neighborFinset v₀ u₀).mpr hu₀v₀.symm)
  have hv₀_mem_R₀ : v₀ ∈ R₀ :=
    Finset.mem_union_left _ ((G₁.mem_neighborFinset u₀ v₀).mpr hu₀v₀)
  have hR₀_card_eq : R₀.card = 2 + (R₀ \ {u₀, v₀}).card := by
    have hP_sub : ({u₀, v₀} : Finset V) ⊆ R₀ :=
      Finset.insert_subset_iff.mpr ⟨hu₀_mem_R₀, Finset.singleton_subset_iff.mpr hv₀_mem_R₀⟩
    have hunion : (R₀ \ {u₀, v₀}) ∪ ({u₀, v₀} : Finset V) = R₀ :=
      Finset.sdiff_union_of_subset hP_sub
    have hdisj : Disjoint (R₀ \ {u₀, v₀}) ({u₀, v₀} : Finset V) := Finset.sdiff_disjoint
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_pair hu₀_ne_v₀] at hcard
    omega
  let r₀ : ℕ := 2 + (R₀ \ {u₀, v₀}).card
  let n' : ℕ := r₀ + (Finset.univ \ R₀).card
  let φ : V ≃ Fin n' := partitionEquiv R₀ hu₀_ne_v₀ hu₀_mem_R₀ hv₀_mem_R₀
  let G' : SimpleGraph (Fin n') := G₁.comap φ.symm
  let C' : Finset (Sym2 (Fin n')) := C₁.image (Sym2.map φ)
  have hr₀_eq : r₀ = R₀.card := hR₀_card_eq.symm
  have hr₀_ge : 2 ≤ r₀ := by omega
  have hr₀_le_n' : r₀ ≤ n' := by omega
  have h0_lt : 0 < n' := by omega
  have h1_lt : 1 < n' := by omega
  have hΔ_pos : 1 ≤ Δ := by
    have : 1 ≤ G₁.degree u₀ := by
      rw [← G₁.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v₀, (G₁.mem_neighborFinset u₀ v₀).mpr hu₀v₀⟩
    have := hG₁_deg u₀
    omega
  have hr₀_le_two_Δ : r₀ ≤ 2 * Δ := by
    calc r₀ = R₀.card := hr₀_eq
      _ ≤ (G₁.neighborFinset u₀).card + (G₁.neighborFinset v₀).card := Finset.card_union_le _ _
      _ = G₁.degree u₀ + G₁.degree v₀ := by
          rw [G₁.card_neighborFinset_eq_degree, G₁.card_neighborFinset_eq_degree]
      _ ≤ Δ + Δ := Nat.add_le_add (hG₁_deg u₀) (hG₁_deg v₀)
      _ = 2 * Δ := by omega
  have hφ_u₀ : φ u₀ = ⟨0, h0_lt⟩ := Fin.ext (partitionEquiv_a R₀ hu₀_ne_v₀ hu₀_mem_R₀ hv₀_mem_R₀)
  have hφ_v₀ : φ v₀ = ⟨1, h1_lt⟩ := Fin.ext (partitionEquiv_b R₀ hu₀_ne_v₀ hu₀_mem_R₀ hv₀_mem_R₀)
  have hG'_deg : MaxDegreeLe G' Δ := fun v => by
    calc G'.degree v = G₁.degree (φ.symm v) := by convert degree_comap_equiv G₁ φ v
      _ ≤ Δ := hG₁_deg (φ.symm v)
  have hC'_card : C'.card = C₁.card :=
    Finset.card_image_of_injective C₁ (Sym2.map.injective φ.injective)
  have hC'_clique : IsStrongClique G' C' T := by
    have hC₁_ge : T ≤ C₁.card := hC₁_clique.card_ge
    refine ⟨by omega, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨e₁, he₁, rfl⟩
      have hedge := hC₁_clique.subset_edges e₁ he₁
      induction e₁ using Sym2.ind with
      | _ x y => simpa [G', SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj] using hedge
    · intro e₁ he₁ e₂ he₂
      rcases Finset.mem_image.mp he₁ with ⟨f₁, hf₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨f₂, hf₂, rfl⟩
      rcases hC₁_clique.pairwise_strong f₁ hf₁ f₂ hf₂ with ⟨a, b, ha, hb, hab⟩
      refine ⟨φ a, φ b, Sym2.mem_map.mpr ⟨a, ha, rfl⟩, Sym2.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
      rcases hab with rfl | h
      · exact Or.inl rfl
      · right; simpa [G', SimpleGraph.comap_adj] using h
  have hseed_mem : s(⟨0, h0_lt⟩, ⟨1, h1_lt⟩) ∈ C' := by
    rw [← hφ_u₀, ← hφ_v₀]
    exact Finset.mem_image.mpr ⟨s(u₀, v₀), he₀_mem', by simp⟩
  have hlt_r₀_iff : ∀ v : Fin n', v.1 < r₀ ↔ φ.symm v ∈ R₀ := fun v => by
    have h := partitionEquiv_lt_r0_iff R₀ hu₀_ne_v₀ hu₀_mem_R₀ hv₀_mem_R₀ (φ.symm v)
    simpa [φ, r₀] using h
  have hR₀_in : ∀ v : Fin n', 2 ≤ v.1 → v.1 < r₀ →
      G'.Adj ⟨0, h0_lt⟩ v ∨ G'.Adj ⟨1, h1_lt⟩ v := by
    intro v _ hlt
    have hvR : φ.symm v ∈ R₀ := (hlt_r₀_iff v).mp hlt
    simp only [R₀, Finset.mem_union, SimpleGraph.mem_neighborFinset] at hvR
    rcases hvR with h | h
    · left; simpa [G', SimpleGraph.comap_adj, ← hφ_u₀] using h
    · right; simpa [G', SimpleGraph.comap_adj, ← hφ_v₀] using h
  have hR₀_out : ∀ v : Fin n', r₀ ≤ v.1 →
      ¬ G'.Adj ⟨0, h0_lt⟩ v ∧ ¬ G'.Adj ⟨1, h1_lt⟩ v := by
    intro v hge
    have hvR : φ.symm v ∉ R₀ := fun h => by have := (hlt_r₀_iff v).mpr h; omega
    simp only [R₀, Finset.mem_union, SimpleGraph.mem_neighborFinset, not_or] at hvR
    exact ⟨fun hadj => hvR.1 (by simpa [G', SimpleGraph.comap_adj, ← hφ_u₀] using hadj),
           fun hadj => hvR.2 (by simpa [G', SimpleGraph.comap_adj, ← hφ_v₀] using hadj)⟩
  have hall_meet_R₀ : ∀ e ∈ C', ∃ u ∈ e, u.1 < r₀ := by
    intro e he
    rcases hC'_clique.pairwise_strong e he _ hseed_mem with ⟨a, b, ha, hb, hab⟩
    refine ⟨a, ha, (hlt_r₀_iff a).mpr ?_⟩
    simp only [Sym2.mem_iff] at hb
    rcases hb with rfl | rfl
    · rcases hab with rfl | hadj
      · rw [← hφ_u₀, Equiv.symm_apply_apply]; exact hu₀_mem_R₀
      · refine Finset.mem_union_left _ ((G₁.mem_neighborFinset u₀ _).mpr ?_)
        have hadj' : G₁.Adj (φ.symm a) (φ.symm ⟨0, h0_lt⟩) := hadj
        rw [← hφ_u₀, Equiv.symm_apply_apply] at hadj'
        exact hadj'.symm
    · rcases hab with rfl | hadj
      · rw [← hφ_v₀, Equiv.symm_apply_apply]; exact hv₀_mem_R₀
      · refine Finset.mem_union_right _ ((G₁.mem_neighborFinset v₀ _).mpr ?_)
        have hadj' : G₁.Adj (φ.symm a) (φ.symm ⟨1, h1_lt⟩) := hadj
        rw [← hφ_v₀, Equiv.symm_apply_apply] at hadj'
        exact hadj'.symm
  have hvertex_min : ∀ v : Fin n', ∃ e ∈ C', v ∈ e := by
    intro v
    rcases hV_min (φ.symm v) with ⟨e₁, he₁, hv₁⟩
    exact ⟨Sym2.map φ e₁, Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩,
      Sym2.mem_map.mpr ⟨φ.symm v, hv₁, φ.apply_symm_apply v⟩⟩
  have houtside_to_S : ∀ o : Fin n', r₀ ≤ o.1 →
      ∃ s : Fin n', 2 ≤ s.1 ∧ s.1 < r₀ ∧ s(s, o) ∈ C' := by
    intro o ho
    rcases hvertex_min o with ⟨e, heC, hoe⟩
    rcases hall_meet_R₀ e heC with ⟨s, hse, hs_lt⟩
    have hs_ne_o : s ≠ o := fun h => by subst h; omega
    have he_eq : e = s(s, o) := by
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.mem_iff] at hoe hse
        rcases hse with rfl | rfl <;> rcases hoe with rfl | rfl
        · exact absurd rfl hs_ne_o
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hs_ne_o
    subst he_eq
    have hadj : G'.Adj s o := (G'.mem_edgeSet).mp (hC'_clique.subset_edges _ heC)
    have hno := hR₀_out o ho
    have hs0 : s.1 ≠ 0 := fun h0 => by
      have hs_eq : s = ⟨0, h0_lt⟩ := Fin.ext h0
      exact hno.1 (hs_eq ▸ hadj)
    have hs1 : s.1 ≠ 1 := fun h1 => by
      have hs_eq : s = ⟨1, h1_lt⟩ := Fin.ext h1
      exact hno.2 (hs_eq ▸ hadj)
    exact ⟨s, by omega, hs_lt, heC⟩
  have hc'_pullback : ∀ u v : Fin n', s(u, v) ∈ C' → s(φ.symm u, φ.symm v) ∈ C₁ := by
    intro u v huv
    rcases Finset.mem_image.mp huv with ⟨f, hf, hfeq⟩
    induction f using Sym2.ind with
    | _ a b =>
      have hpair : s(φ a, φ b) = s(u, v) := by simpa [Sym2.map_mk] using hfeq
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using hf
      · simpa [Sym2.eq_swap] using hf
  have hmin_nbhd : ∀ u v : Fin n', s(u, v) ∈ C' →
      r₀ ≤ (G'.neighborFinset u ∪ G'.neighborFinset v).card := by
    intro u v huv
    have hcard_comap : (G'.neighborFinset u ∪ G'.neighborFinset v).card =
        (G₁.neighborFinset (φ.symm u) ∪ G₁.neighborFinset (φ.symm v)).card := by
      convert card_union_neighborFinset_comap_equiv G₁ φ u v
    rw [hcard_comap]
    have huv₁ := hc'_pullback u v huv
    have hadj₁ : G₁.Adj (φ.symm u) (φ.symm v) :=
      (G₁.mem_edgeSet).mp (hC₁_clique.subset_edges _ huv₁)
    have hmin := he₀_min _ huv₁
    rw [← hpair_eq, edgeClosedNbhd_eq_union G₁ hu₀v₀, edgeClosedNbhd_eq_union G₁ hadj₁] at hmin
    rw [hr₀_eq]
    exact hmin
  have hmax_sigmaC : ∀ u v : Fin n', s(u, v) ∈ C' →
      (G'.neighborFinset u ∪ G'.neighborFinset v).card = r₀ →
      cliqueDeg C' u + cliqueDeg C' v ≤
        cliqueDeg C' ⟨0, h0_lt⟩ + cliqueDeg C' ⟨1, h1_lt⟩ := by
    intro u v huv hcard
    have huv₁ := hc'_pullback u v huv
    have hadj₁ : G₁.Adj (φ.symm u) (φ.symm v) :=
      (G₁.mem_edgeSet).mp (hC₁_clique.subset_edges _ huv₁)
    have hne₁ : φ.symm u ≠ φ.symm v := G₁.ne_of_adj hadj₁
    have hcard₁ : (edgeClosedNbhd G₁ s(φ.symm u, φ.symm v)).card =
        (edgeClosedNbhd G₁ e_min).card := by
      rw [edgeClosedNbhd_eq_union G₁ hadj₁]
      have hcard_comap : (G'.neighborFinset u ∪ G'.neighborFinset v).card =
          (G₁.neighborFinset (φ.symm u) ∪ G₁.neighborFinset (φ.symm v)).card := by
        convert card_union_neighborFinset_comap_equiv G₁ φ u v
      rw [hcard_comap] at hcard
      have hR₀_min : R₀.card = (edgeClosedNbhd G₁ e_min).card := by
        rw [← he₀_card, ← hpair_eq, edgeClosedNbhd_eq_union G₁ hu₀v₀]
      rw [hr₀_eq, hR₀_min] at hcard
      exact hcard
    have hle_sig := he₀_max _ (Finset.mem_filter.mpr ⟨huv₁, hcard₁⟩)
    rw [← hpair_eq, edgeSigmaC_pair C₁ hu₀_ne_v₀, edgeSigmaC_pair C₁ hne₁] at hle_sig
    have hdu : cliqueDeg C' u = cliqueDeg C₁ (φ.symm u) := by convert cliqueDeg_image_equiv C₁ φ u
    have hdv : cliqueDeg C' v = cliqueDeg C₁ (φ.symm v) := by convert cliqueDeg_image_equiv C₁ φ v
    have hd0 : cliqueDeg C' ⟨0, h0_lt⟩ = cliqueDeg C₁ (φ.symm ⟨0, h0_lt⟩) := by
      convert cliqueDeg_image_equiv C₁ φ ⟨0, h0_lt⟩
    have hd1 : cliqueDeg C' ⟨1, h1_lt⟩ = cliqueDeg C₁ (φ.symm ⟨1, h1_lt⟩) := by
      convert cliqueDeg_image_equiv C₁ φ ⟨1, h1_lt⟩
    have h0' : φ.symm ⟨0, h0_lt⟩ = u₀ := by rw [← hφ_u₀, Equiv.symm_apply_apply]
    have h1' : φ.symm ⟨1, h1_lt⟩ = v₀ := by rw [← hφ_v₀, Equiv.symm_apply_apply]
    rw [hdu, hdv, hd0, hd1, h0', h1']
    exact hle_sig
  have hseed_orient : cliqueDeg C' ⟨1, h1_lt⟩ ≤ cliqueDeg C' ⟨0, h0_lt⟩ := by
    have hd0 : cliqueDeg C' ⟨0, h0_lt⟩ = cliqueDeg C₁ (φ.symm ⟨0, h0_lt⟩) := by
      convert cliqueDeg_image_equiv C₁ φ ⟨0, h0_lt⟩
    have hd1 : cliqueDeg C' ⟨1, h1_lt⟩ = cliqueDeg C₁ (φ.symm ⟨1, h1_lt⟩) := by
      convert cliqueDeg_image_equiv C₁ φ ⟨1, h1_lt⟩
    have h0' : φ.symm ⟨0, h0_lt⟩ = u₀ := by rw [← hφ_u₀, Equiv.symm_apply_apply]
    have h1' : φ.symm ⟨1, h1_lt⟩ = v₀ := by rw [← hφ_v₀, Equiv.symm_apply_apply]
    rw [hd0, hd1, h0', h1']
    exact hdeg_orient
  have hn'_bound := layout_n_bound G' C' hr₀_ge hr₀_le_n' hG'_deg hC'_clique hR₀_in houtside_to_S
  have hT_tight := layout_T_tight G' C' hr₀_ge hr₀_le_n' hG'_deg hC'_clique hseed_mem hR₀_out hall_meet_R₀
  have hT_bound := layout_T_bound hΔ_pos hr₀_ge hr₀_le_two_Δ hT_tight
  have hhandshaking := layout_handshaking G' C' hG'_deg hC'_clique
  exact ⟨{
    toReducedWitness := {
      n' := n', r₀ := r₀, G' := G', C' := C'
      hr₀_ge := hr₀_ge, hr₀_le_n' := hr₀_le_n', hr₀_le_two_Δ := hr₀_le_two_Δ
      hT_tight := hT_tight, hT_bound := hT_bound, hn'_bound := hn'_bound
      hhandshaking := hhandshaking, hmaxDeg := hG'_deg, hclique := hC'_clique
      hseed_mem := hseed_mem, hR₀_in := hR₀_in, hR₀_out := hR₀_out
      hall_meet_R₀ := hall_meet_R₀, hvertex_min := hvertex_min
      houtside_to_S := houtside_to_S, hmin_nbhd := hmin_nbhd
    }
    hmax_sigmaC := hmax_sigmaC
    hseed_orient := hseed_orient
  }, hP_comap φ hPG₁⟩

theorem strong_clique_reduction6_inv
    (P : ∀ {W : Type}, SimpleGraph W → Prop)
    (hP_ind : ∀ {W : Type} {H : SimpleGraph W} (S : Set W), P H → P (H.induce S))
    (hP_comap : ∀ {W₁ W₂ : Type} {H : SimpleGraph W₁} (e : W₁ ≃ W₂), P H → P (H.comap e.symm))
    {N Δ T : ℕ} (hT : 1 ≤ T)
    (G : SimpleGraph (Fin N)) (hΔ : MaxDegreeLe G Δ)
    (C : Finset (Sym2 (Fin N))) (hC : IsStrongClique G C T) (hPG : P G) :
    ∃ w : ReducedWitness6 Δ T, P w.G' := by
  let V_act := {v : Fin N // ∃ e ∈ C, v ∈ e}
  let G₁ : SimpleGraph V_act := G.induce {v : Fin N | ∃ e ∈ C, v ∈ e}
  let C₁ : Finset (Sym2 V_act) :=
    Finset.univ.filter fun e => Sym2.map Subtype.val e ∈ C
  have hG₁_deg : MaxDegreeLe G₁ Δ := fun v => by
    have hinj : (G₁.neighborFinset v).image Subtype.val ⊆ G.neighborFinset v.1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact hy
    have hle := Finset.card_le_card hinj
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
        G₁.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hle
    exact hle.trans (hΔ v.1)
  have hC_lift : ∀ e ∈ C, ∃ e₁ : Sym2 V_act, Sym2.map Subtype.val e₁ = e := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      refine ⟨s(⟨x, s(x, y), he, Sym2.mem_mk_left x y⟩, ⟨y, s(x, y), he, Sym2.mem_mk_right x y⟩), rfl⟩
  have hC₁_clique : IsStrongClique G₁ C₁ T := by
    have hC_sub_img : C ⊆ C₁.image (Sym2.map Subtype.val) := by
      intro e he
      rcases hC_lift e he with ⟨e₁, rfl⟩
      exact Finset.mem_image.mpr ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
    have hcard : T ≤ C₁.card := (hC.card_ge).trans ((Finset.card_le_card hC_sub_img).trans Finset.card_image_le)
    refine ⟨hcard, ?_, ?_⟩
    · intro e₁ he₁
      have he : Sym2.map Subtype.val e₁ ∈ C := (Finset.mem_filter.mp he₁).2
      have hedge := hC.subset_edges _ he
      induction e₁ using Sym2.ind with
      | _ x y => exact hedge
    · intro e₁ he₁ e₂ he₂
      have he₁' := (Finset.mem_filter.mp he₁).2
      have he₂' := (Finset.mem_filter.mp he₂).2
      rcases hC.pairwise_strong _ he₁' _ he₂' with ⟨a, b, ha, hb, hab⟩
      rw [Sym2.mem_map] at ha hb
      rcases ha with ⟨a', ha', rfl⟩
      rcases hb with ⟨b', hb', rfl⟩
      refine ⟨a', b', ha', hb', ?_⟩
      rcases hab with h_eq | h_adj
      · exact Or.inl (Subtype.ext h_eq)
      · exact Or.inr h_adj
  have hV_min : ∀ v : V_act, ∃ e ∈ C₁, v ∈ e := fun v => by
    rcases v.2 with ⟨e, he, hve⟩
    rcases hC_lift e he with ⟨e₁, he₁_eq⟩
    refine ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁_eq.symm ▸ he⟩, ?_⟩
    have hmem : v.1 ∈ Sym2.map Subtype.val e₁ := he₁_eq.symm ▸ hve
    rcases Sym2.mem_map.mp hmem with ⟨u, hu, hu_eq⟩
    exact Subtype.ext hu_eq ▸ hu
  exact reduction6_from_active_inv P hP_comap hT G₁ hG₁_deg C₁ hC₁_clique hV_min (hP_ind _ hPG)

theorem strong_clique_reduction6_c6 {N Δ T : ℕ} (hT : 1 ≤ T)
    (G : SimpleGraph (Fin N)) (hΔ : MaxDegreeLe G Δ)
    (C : Finset (Sym2 (Fin N))) (hC : IsStrongClique G C T) (hC6 : C6Free G) :
    Nonempty (ReducedWitnessC6 Δ T) := by
  obtain ⟨w, hwC6⟩ := strong_clique_reduction6_inv
    (fun {W} H => C6Free H)
    (fun S h => C6Free.induce S h)
    (fun e h => C6Free.comap_equiv e.symm h)
    hT G hΔ C hC hC6
  exact ⟨⟨w, hwC6⟩⟩

theorem reduced_defect_inequality {Δ T : ℕ} (w : ReducedWitness Δ T)
    {u v : Fin w.n'} (huv : s(u, v) ∈ w.C') :
    (Δ - w.G'.degree u) + (Δ - w.G'.degree v) +
      (w.G'.neighborFinset u ∩ w.G'.neighborFinset v).card ≤ 2 * Δ - w.r₀ := by
  have hu := w.hmaxDeg u
  have hv := w.hmaxDeg v
  have hr := w.hmin_nbhd u v huv
  have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset u) (w.G'.neighborFinset v)
  rw [w.G'.card_neighborFinset_eq_degree, w.G'.card_neighborFinset_eq_degree] at hie
  omega

theorem reduced_min_degree {Δ T : ℕ} (w : ReducedWitness Δ T) (v : Fin w.n') :
    w.r₀ - Δ ≤ w.G'.degree v := by
  rcases w.hvertex_min v with ⟨e, heC, hve⟩
  obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
  have hdef := reduced_defect_inequality w heC
  have hx := w.hmaxDeg x
  have hy := w.hmaxDeg y
  have hr₀ := w.hr₀_le_two_Δ
  simp only [Sym2.mem_iff] at hve
  rcases hve with rfl | rfl <;> omega

theorem reduced_bounds_6_21_basic (w : ReducedWitness 6 21) :
    6 ≤ w.r₀ ∧ w.r₀ ≤ 12 ∧ 7 ≤ w.n' ∧ w.n' ≤ w.r₀ + 5 * (w.r₀ - 2) := by
  have h1 := w.hr₀_ge
  have h2 := w.hr₀_le_two_Δ
  have h3 := w.hT_tight
  have h4 := w.hn'_bound
  have h5 := w.hhandshaking
  omega

end

end D6
