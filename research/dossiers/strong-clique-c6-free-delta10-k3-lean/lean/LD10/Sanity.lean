/-
  `LD10/Sanity.lean`: Sharpness and anti-vacuity checks (`S1`–`S4`) at `Δ ≥ 10`:
  - `hairyK5Delta_sharp`: sharpness for every `10 ≤ Δ`
  - `hairyK5Delta10_concrete`: concrete `Δ = 10` (`Fin 35`, `|C| = 40 = 5 * 10 - 10`)
  - `empty_graph_nonvacuity_d10`: `Fin 0` empty-graph check at `Δ = 10`
  - `k3_killer_nonvacuity_d7`: `Fin 7` witness instantiating `LD10.case_U_eq_4_k3_killer` at `Δ = 7`
    (with `CRITIQUE_1B.md` `MAJOR-1` and `MINOR-4` fixes applied)
-/

import LD10.Main
import LD10.CaseU4_K3
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace LD10

open SimpleGraph CCKP43

/-! ### S1 & S2: Computable `hairyK5Delta Δ` Sharpness for EVERY `Δ ≥ 10` (incl. `Δ = 10`) -/

def hairyK5DeltaAdj (Δ : ℕ) (u v : Fin (5 * (Δ - 3))) : Bool :=
  (decide (u.1 < 5) && decide (v.1 < 5) && (u != v)) ||
  (decide (u.1 < 5) && decide (5 ≤ v.1) && (v.1 % 5 == u.1)) ||
  (decide (v.1 < 5) && decide (5 ≤ u.1) && (u.1 % 5 == v.1))

/-- **S1 Graph (`PROOF_1B_D10.md` §1.3):** Hairy `K₅` on `Fin (5 * (Δ - 3))`. -/
def hairyK5Delta (Δ : ℕ) : SimpleGraph (Fin (5 * (Δ - 3))) where
  Adj u v := hairyK5DeltaAdj Δ u v = true
  symm := ⟨fun u v h => by
    simp only [hairyK5DeltaAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, beq_iff_eq, and_assoc, or_assoc] at h ⊢
    rcases h with ⟨hu, hv, huv⟩ | ⟨hu, hv, hmod⟩ | ⟨hv, hu, hmod⟩
    · exact Or.inl ⟨hv, hu, huv.symm⟩
    · exact Or.inr (Or.inr ⟨hu, hv, hmod⟩)
    · exact Or.inr (Or.inl ⟨hv, hu, hmod⟩)⟩
  loopless := ⟨fun u h => by
    simp only [hairyK5DeltaAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, beq_iff_eq, and_assoc, or_assoc] at h
    rcases h with ⟨_, _, hne⟩ | ⟨hu, hv, _⟩ | ⟨hv, hu, _⟩
    · exact hne rfl
    · omega
    · omega⟩

/-- Computable `DecidableRel` instance for `hairyK5Delta Δ`. -/
instance instDecidableRelHairyK5DeltaAdj (Δ : ℕ) : DecidableRel (hairyK5Delta Δ).Adj :=
  fun u v => inferInstanceAs (Decidable (hairyK5DeltaAdj Δ u v = true))

def hairyK5DeltaEdges (Δ : ℕ) : Finset (Sym2 (Fin (5 * (Δ - 3)))) :=
  (hairyK5Delta Δ).edgeFinset

private lemma hairyK5Delta_adj_iff {Δ : ℕ} {u v : Fin (5 * (Δ - 3))} :
    (hairyK5Delta Δ).Adj u v ↔
      (u.1 < 5 ∧ v.1 < 5 ∧ u ≠ v) ∨
      (u.1 < 5 ∧ 5 ≤ v.1 ∧ v.1 % 5 = u.1) ∨
      (v.1 < 5 ∧ 5 ≤ u.1 ∧ u.1 % 5 = v.1) := by
  simp only [hairyK5Delta, hairyK5DeltaAdj, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, beq_iff_eq, and_assoc, or_assoc]

private lemma hairyK5Delta_degree_core {Δ : ℕ} (hΔ : 5 ≤ Δ) {u : Fin (5 * (Δ - 3))}
    (hu : u.1 < 5) :
    (hairyK5Delta Δ).degree u = Δ := by
  let A : Finset (Fin (5 * (Δ - 3))) := Finset.univ.filter fun v => v.1 < 5 ∧ v ≠ u
  let B : Finset (Fin (5 * (Δ - 3))) := Finset.univ.filter fun v => 5 ≤ v.1 ∧ v.1 % 5 = u.1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have h1 := (Finset.mem_filter.mp hvA).2.1
    have h2 := (Finset.mem_filter.mp hvB).2.1
    omega
  have hnbr : (hairyK5Delta Δ).neighborFinset u = A ∪ B := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, hairyK5Delta_adj_iff, Finset.mem_union,
      A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, hv, hne⟩ | ⟨_, hv, hmod⟩ | ⟨_, hu5, _⟩)
      · exact Or.inl ⟨hv, hne.symm⟩
      · exact Or.inr ⟨hv, hmod⟩
      · omega
    · rintro (⟨hv, hne⟩ | ⟨hv, hmod⟩)
      · exact Or.inl ⟨hu, hv, hne.symm⟩
      · exact Or.inr (Or.inl ⟨hu, hv, hmod⟩)
  have hA_card : A.card = 4 := by
    have heq : A.card = ((Finset.univ : Finset (Fin 5)).erase ⟨u.1, hu⟩).card := by
      refine Finset.card_bij (fun v hv => ⟨v.1, (Finset.mem_filter.mp hv).2.1⟩) ?_ ?_ ?_
      · intro v hv
        have hv' := (Finset.mem_filter.mp hv).2
        exact Finset.mem_erase.mpr
          ⟨fun h => hv'.2 (Fin.ext (congrArg (fun z : Fin 5 => z.1) h)), Finset.mem_univ _⟩
      · intro v₁ _ v₂ _ heq
        exact Fin.ext (congrArg (fun z : Fin 5 => z.1) heq)
      · intro y hy
        have hy' := Finset.mem_erase.mp hy
        refine ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt,
          fun h => hy'.1 (Fin.ext (congrArg (fun z : Fin (5 * (Δ - 3)) => z.1) h))⟩,
          Fin.ext rfl⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hB_card : B.card = Δ - 4 := by
    have heq : B.card = (Finset.univ : Finset (Fin (Δ - 4))).card := by
      refine Finset.card_bij (fun v _ => ⟨v.1 / 5 - 1, by omega⟩) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ heq
        have hv₁' := (Finset.mem_filter.mp hv₁).2
        have hv₂' := (Finset.mem_filter.mp hv₂).2
        have hval := congrArg (fun z : Fin (Δ - 4) => z.1) heq
        dsimp at hval
        exact Fin.ext (by omega)
      · intro r _
        refine ⟨⟨5 * (r.1 + 1) + u.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
    rw [heq, Finset.card_fin]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_union_of_disjoint hdisj,
    hA_card, hB_card]
  omega

private lemma hairyK5Delta_neighborFinset_leaf {Δ : ℕ} {u : Fin (5 * (Δ - 3))}
    (hu : 5 ≤ u.1) :
    (hairyK5Delta Δ).neighborFinset u = {⟨u.1 % 5, by omega⟩} := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, hairyK5Delta_adj_iff, Finset.mem_singleton]
  constructor
  · rintro (⟨hu5, _⟩ | ⟨hu5, _⟩ | ⟨_, _, hmod⟩)
    · omega
    · omega
    · exact Fin.ext hmod.symm
  · rintro rfl
    exact Or.inr (Or.inr ⟨Nat.mod_lt _ (by omega), hu, rfl⟩)

private lemma hairyK5Delta_degree_leaf {Δ : ℕ} {u : Fin (5 * (Δ - 3))} (hu : 5 ≤ u.1) :
    (hairyK5Delta Δ).degree u = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hairyK5Delta_neighborFinset_leaf hu,
    Finset.card_singleton]

/-- **S1 (`hairyK5Delta_sharp`):** For EVERY `Δ ≥ 10`, hairy `K₅` on `Fin (5 * (Δ - 3))` has
    exact `maxDegree = Δ`, is `C₆`-free, has a pure-Mathlib strong clique of size `5 * Δ - 10`,
    and achieves equality in `LD10.c6free_strongClique_le_fin_d10`. -/
theorem hairyK5Delta_sharp (Δ : ℕ) (hΔ : 10 ≤ Δ) :
    (hairyK5Delta Δ).maxDegree = Δ ∧
    (¬ ∃ (u : Fin (5 * (Δ - 3))) (p : (hairyK5Delta Δ).Walk u u), p.IsCycle ∧ p.length = 6) ∧
    (∀ e ∈ hairyK5DeltaEdges Δ, e ∈ (hairyK5Delta Δ).edgeSet) ∧
    (∀ (e₁ : Sym2 (Fin (5 * (Δ - 3)))) (_ : e₁ ∈ hairyK5DeltaEdges Δ)
       (e₂ : Sym2 (Fin (5 * (Δ - 3)))) (_ : e₂ ∈ hairyK5DeltaEdges Δ)
       (he₁ : e₁ ∈ (hairyK5Delta Δ).edgeSet) (he₂ : e₂ ∈ (hairyK5Delta Δ).edgeSet),
       (hairyK5Delta Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
    (hairyK5DeltaEdges Δ).card = 5 * Δ - 10 ∧
    (hairyK5DeltaEdges Δ).card ≤ 5 * (hairyK5Delta Δ).maxDegree - 10 := by
  have hmax_le : (hairyK5Delta Δ).maxDegree ≤ Δ := by
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ Δ fun v => ?_
    by_cases hv : v.1 < 5
    · rw [hairyK5Delta_degree_core (by omega) hv]
    · rw [hairyK5Delta_degree_leaf (by omega)]
      omega
  have hmax_ge : Δ ≤ (hairyK5Delta Δ).maxDegree := by
    let v₀ : Fin (5 * (Δ - 3)) := ⟨0, by omega⟩
    have hdeg0 : (hairyK5Delta Δ).degree v₀ = Δ :=
      hairyK5Delta_degree_core (by omega) (by dsimp [v₀]; omega)
    have hle := (hairyK5Delta Δ).degree_le_maxDegree v₀
    omega
  have hmax : (hairyK5Delta Δ).maxDegree = Δ := le_antisymm hmax_le hmax_ge
  have hC6 : ¬ ∃ (u : Fin (5 * (Δ - 3))) (p : (hairyK5Delta Δ).Walk u u),
      p.IsCycle ∧ p.length = 6 := by
    rintro ⟨u, p, hp, hplen⟩
    have hcore : ∀ i < 6, (p.getVert i).1 < 5 := by
      intro i _
      obtain ⟨a, b, hab, ha, hb⟩ := isCycle_exists_two_adj hp (p.getVert_mem_support i)
      by_contra hlt
      have ha' : a ∈ (hairyK5Delta Δ).neighborFinset (p.getVert i) :=
        ((hairyK5Delta Δ).mem_neighborFinset _ _).mpr ha
      have hb' : b ∈ (hairyK5Delta Δ).neighborFinset (p.getVert i) :=
        ((hairyK5Delta Δ).mem_neighborFinset _ _).mpr hb
      rw [hairyK5Delta_neighborFinset_leaf (by omega), Finset.mem_singleton] at ha' hb'
      exact hab (ha'.trans hb'.symm)
    let S := (Finset.range 6).image fun i => (p.getVert i).1
    have hS_inj : Set.InjOn (fun i => (p.getVert i).1) (Finset.range 6 : Set ℕ) := by
      intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      exact hp.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) (Fin.ext heq)
    have hS_card : S.card = 6 := by rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
    have hS_sub : S ⊆ Finset.range 5 := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr (hcore i (Finset.mem_range.mp hi))
    have hle := Finset.card_le_card hS_sub
    rw [hS_card, Finset.card_range] at hle
    omega
  have hedges : ∀ e ∈ hairyK5DeltaEdges Δ, e ∈ (hairyK5Delta Δ).edgeSet := by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mp he
  have hstrong : ∀ (e₁ : Sym2 (Fin (5 * (Δ - 3)))) (_ : e₁ ∈ hairyK5DeltaEdges Δ)
      (e₂ : Sym2 (Fin (5 * (Δ - 3)))) (_ : e₂ ∈ hairyK5DeltaEdges Δ)
      (he₁ : e₁ ∈ (hairyK5Delta Δ).edgeSet) (he₂ : e₂ ∈ (hairyK5Delta Δ).edgeSet),
      (hairyK5Delta Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2 := by
    intro e₁ _ e₂ _ he₁ he₂
    refine (strongAdj_iff_lineGraph_edist_le_two (hairyK5Delta Δ) ⟨e₁, he₁⟩ ⟨e₂, he₂⟩).mp ?_
    have hcore_ep : ∀ {e : Sym2 (Fin (5 * (Δ - 3)))},
        e ∈ (hairyK5Delta Δ).edgeSet → ∃ a ∈ e, a.1 < 5 := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet, hairyK5Delta_adj_iff] at he
        rcases he with ⟨hx, _, _⟩ | ⟨hx, _, _⟩ | ⟨hy, _, _⟩
        · exact ⟨x, Sym2.mem_mk_left x y, hx⟩
        · exact ⟨x, Sym2.mem_mk_left x y, hx⟩
        · exact ⟨y, Sym2.mem_mk_right x y, hy⟩
    obtain ⟨a, ha₁, ha5⟩ := hcore_ep he₁
    obtain ⟨b, hb₂, hb5⟩ := hcore_ep he₂
    refine ⟨a, b, ha₁, hb₂, ?_⟩
    by_cases hab : a = b
    · exact Or.inl hab
    · exact Or.inr (hairyK5Delta_adj_iff.mpr (Or.inl ⟨ha5, hb5, hab⟩))
  have hcard : (hairyK5DeltaEdges Δ).card = 5 * Δ - 10 := by
    have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (hairyK5Delta Δ)
    let core : Finset (Fin (5 * (Δ - 3))) := Finset.univ.filter fun v => v.1 < 5
    let leaves : Finset (Fin (5 * (Δ - 3))) := Finset.univ.filter fun v => 5 ≤ v.1
    have hcore_card : core.card = 5 := by
      have heq : core.card = (Finset.univ : Finset (Fin 5)).card := by
        refine Finset.card_bij (fun v hv => ⟨v.1, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact Fin.ext (congrArg (fun z : Fin 5 => z.1) h)
        · intro i _; exact ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩
      rw [heq, Finset.card_fin]
    have hdisj_cl : Disjoint core leaves := by
      rw [Finset.disjoint_left]
      intro v hc hl
      have h1 := (Finset.mem_filter.mp hc).2
      have h2 := (Finset.mem_filter.mp hl).2
      omega
    have hunion_cl : Finset.univ = core ∪ leaves := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, core, leaves, Finset.mem_filter, true_and,
        true_iff]
      omega
    have hleaves_card : leaves.card = 5 * (Δ - 3) - 5 := by
      have h := congrArg Finset.card hunion_cl
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj_cl, hcore_card] at h
      omega
    have hsum_deg :
        (∑ v : Fin (5 * (Δ - 3)), (hairyK5Delta Δ).degree v) =
          5 * Δ + (5 * (Δ - 3) - 5) := by
      calc
        ∑ v : Fin (5 * (Δ - 3)), (hairyK5Delta Δ).degree v
            = ∑ v ∈ core, (hairyK5Delta Δ).degree v +
              ∑ v ∈ leaves, (hairyK5Delta Δ).degree v := by
          rw [← Finset.sum_union hdisj_cl, ← hunion_cl]
        _ = ∑ _v ∈ core, Δ + ∑ _v ∈ leaves, 1 := by
          congr 1
          · exact Finset.sum_congr rfl fun v hv =>
              hairyK5Delta_degree_core (by omega) (Finset.mem_filter.mp hv).2
          · exact Finset.sum_congr rfl fun v hv =>
              hairyK5Delta_degree_leaf (Finset.mem_filter.mp hv).2
        _ = 5 * Δ + (5 * (Δ - 3) - 5) := by
          rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.sum_const_nat (fun _ _ => rfl),
            hcore_card, hleaves_card, mul_one]
    change ∑ v : Fin (5 * (Δ - 3)), (hairyK5Delta Δ).degree v = 2 * (hairyK5DeltaEdges Δ).card at hhand
    omega
  have hle_raw := c6free_strongClique_le_fin_d10 (hairyK5Delta Δ) hΔ (le_of_eq hmax) hC6
    (hairyK5DeltaEdges Δ) hedges hstrong
  have hle : (hairyK5DeltaEdges Δ).card ≤ 5 * (hairyK5Delta Δ).maxDegree - 10 := by
    rw [hmax]; exact hle_raw
  exact ⟨hmax, hC6, hedges, hstrong, hcard, hle⟩

/-- **S2 (`hairyK5Delta10_concrete`):** Concrete `Δ = 10` (`Fin 35`, exact `maxDegree = 10`,
    `|C| = 40 = 5 * 10 - 10`) boundary witness passing through `c6free_strongClique_le_maxDegree_d10`. -/
theorem hairyK5Delta10_concrete :
    (hairyK5Delta 10).maxDegree = 10 ∧
    (hairyK5DeltaEdges 10).card = 40 ∧
    (hairyK5DeltaEdges 10).card ≤ 5 * (hairyK5Delta 10).maxDegree - 10 := by
  have hs := hairyK5Delta_sharp 10 (by omega)
  have hle := c6free_strongClique_le_maxDegree_d10 (hairyK5Delta 10) (by omega)
    hs.2.1 (hairyK5DeltaEdges 10) hs.2.2.1 hs.2.2.2.1
  exact ⟨hs.1, hs.2.2.2.2.1, hle⟩

/-- **S3 (`empty_graph_nonvacuity_d10`):** `Fin 0` check verifying `maxDegree ≤ 10` and `∅.card ≤ 40`. -/
theorem empty_graph_nonvacuity_d10 :
    (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ 10 ∧
    (∅ : Finset (Sym2 (Fin 0))).card ≤ 5 * 10 - 10 := by
  have hdeg : (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ 10 := by
    rw [SimpleGraph.maxDegree_bot_eq_zero]
    omega
  have hC6 : ¬ ∃ (u : Fin 0) (p : (⊥ : SimpleGraph (Fin 0)).Walk u u),
      p.IsCycle ∧ p.length = 6 := by
    rintro ⟨u, _⟩
    exact Fin.elim0 u
  have hle := c6free_strongClique_le_fin_d10 (⊥ : SimpleGraph (Fin 0)) (Δ := 10) (by omega) hdeg hC6
    ∅ (fun _ h => by simp at h) (fun _ h => by simp at h)
  exact ⟨hdeg, hle⟩

/-! ### S4: Permanent `P10-B` (`case_U_eq_4_k3_killer`) Non-Vacuity Witness at Sharp `Δ = 7` -/

def k3WitnessAdj (u v : Fin 7) : Bool :=
  decide (4 ≤ u.1) && decide (4 ≤ v.1) && (u != v)

def k3Witness : SimpleGraph (Fin 7) where
  Adj u v := k3WitnessAdj u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

section ClassicalSanity

open scoped Classical
open LD3

/-- **S4 (`k3_killer_nonvacuity_d7`):** Instantiates `LD10.case_U_eq_4_k3_killer` at `Δ = 7` on
    `k3Witness : SimpleGraph (Fin 7)` (`U = {0,1,2,3}`, `C₀ = {4,5,6} ≅ K₃`, `S = E(K₃)`),
    confirming zero vacuous hypotheses in `CaseU4_K3.lean` (`MAJOR-1` and `MINOR-4` fixes). -/
theorem k3_killer_nonvacuity_d7 :
    let S : Finset (Sym2 (Fin 7)) :=
      {s((4 : Fin 7), (5 : Fin 7)), s((5 : Fin 7), (6 : Fin 7)),
       s((6 : Fin 7), (4 : Fin 7))}
    IsC6Free k3Witness ∧ IsStrongCliqueSet k3Witness S ∧ S.card ≤ 5 * 7 - 10 := by
  intro S
  have hk3_adj : ∀ {u v : Fin 7}, k3Witness.Adj u v ↔ 4 ≤ u.1 ∧ 4 ≤ v.1 ∧ u ≠ v := by
    intro u v
    simp only [k3Witness, k3WitnessAdj, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      and_assoc]
  have hdeg : ∀ v : Fin 7, k3Witness.degree v ≤ 7 := fun v => by
    have hlt := k3Witness.degree_lt_card_verts v
    rw [Fintype.card_fin] at hlt
    exact Nat.le_of_lt hlt
  have hC6 : IsC6Free k3Witness := by
    rintro ⟨u, p, hp, hplen⟩
    have hc0 : ∀ i < 6, 4 ≤ (p.getVert i).1 := by
      intro i _
      obtain ⟨a, b, hab, ha, _⟩ := isCycle_exists_two_adj hp (p.getVert_mem_support i)
      exact (hk3_adj.mp ha).1
    let T := (Finset.range 6).image fun i => (p.getVert i).1
    have hT_inj : Set.InjOn (fun i => (p.getVert i).1) (Finset.range 6 : Set ℕ) := by
      intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      exact hp.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) (Fin.ext heq)
    have hT_card : T.card = 6 := by rw [Finset.card_image_of_injOn hT_inj, Finset.card_range]
    have hT_sub : T ⊆ ({4, 5, 6} : Finset ℕ) := by
      intro n hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      have h4 := hc0 i (Finset.mem_range.mp hi)
      have h7 := (p.getVert i).isLt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have h3 : ({4, 5, 6} : Finset ℕ).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    have hle := Finset.card_le_card hT_sub
    omega
  have hS : IsStrongCliqueSet k3Witness S := by
    refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ => ?_⟩
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
        exact k3Witness.mem_edgeSet.mpr (hk3_adj.mpr ⟨by omega, by omega, by decide⟩)
    · have h4 : ∀ e ∈ S, ∃ a ∈ e, 4 ≤ a.1 := by
        intro e he
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨4, Sym2.mem_mk_left _ _, by decide⟩
        · exact ⟨5, Sym2.mem_mk_left _ _, by decide⟩
        · exact ⟨6, Sym2.mem_mk_left _ _, by decide⟩
      obtain ⟨a, ha₁, ha4⟩ := h4 e₁ he₁
      obtain ⟨b, hb₂, hb4⟩ := h4 e₂ he₂
      refine ⟨a, b, ha₁, hb₂, ?_⟩
      by_cases hab : a = b
      · exact Or.inl hab
      · exact Or.inr (hk3_adj.mpr ⟨ha4, hb4, hab⟩)
  let U : Finset (Fin 7) := {0, 1, 2, 3}
  let C₀ : Finset (Fin 7) := {4, 5, 6}
  have hU : U.card = 4 := by
    simp only [U]
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hdisj : Disjoint U C₀ := by
    rw [Finset.disjoint_left]
    intro x hxU hxC
    simp only [U, C₀, Finset.mem_insert, Finset.mem_singleton] at hxU hxC
    rcases hxU with rfl | rfl | rfl | rfl <;> simp at hxC
  have hpqH : (edgeInducedGraph k3Witness S hS.1).Adj 4 5 := by simp [edgeInducedGraph, S]
  have hqrH : (edgeInducedGraph k3Witness S hS.1).Adj 5 6 := by simp [edgeInducedGraph, S]
  have hrpH : (edgeInducedGraph k3Witness S hS.1).Adj 6 4 := by simp [edgeInducedGraph, S]
  have hdel_mem : ∀ x y : Fin 7, x ∉ U → y ∉ U →
      (edgeInducedGraph k3Witness S hS.1).Adj x y → x ∈ C₀ ∧ y ∈ C₀ := by
    intro x y _ _ hadj
    simp only [edgeInducedGraph, S, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hadj
    rcases hadj with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [C₀]
  exact ⟨hC6, hS, case_U_eq_4_k3_killer (by omega : 7 ≤ 7) hdeg hC6 hS hU hdisj
    (by decide) (by decide) (by decide) (by ext x; simp [C₀]) hpqH hqrH hrpH hdel_mem⟩

end ClassicalSanity

#print axioms hairyK5Delta_sharp
#print axioms hairyK5Delta10_concrete
#print axioms empty_graph_nonvacuity_d10
#print axioms k3_killer_nonvacuity_d7

end LD10