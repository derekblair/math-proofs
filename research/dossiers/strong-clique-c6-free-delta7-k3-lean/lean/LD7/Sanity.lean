/-
  `LD7/Sanity.lean`: Sharpness witnesses (`hairyK5Delta_d7` for all `7 ≤ Δ`, concrete
  `Δ = 7` on `Fin 20` (`|C| = 25`) and `Δ = 8` on `Fin 25` (`|C| = 30`)) and non-vacuity checks
  (`Fin 0` and `ExtR3` `F₁` witness on `Fin 6` inside isolated `section ClassicalSanity`).
-/

import LD7.Main

namespace LD7

open SimpleGraph CCKP43 LD3 LD8

def hairyK5DeltaAdj (Δ : ℕ) (u v : Fin (5 * (Δ - 3))) : Bool :=
  u != v && ((u.1 < 5 && v.1 < 5) ||
    (u.1 < 5 && 5 ≤ v.1 && v.1 % 5 == u.1) ||
    (v.1 < 5 && 5 ≤ u.1 && u.1 % 5 == v.1))

def hairyK5Delta (Δ : ℕ) : SimpleGraph (Fin (5 * (Δ - 3))) where
  Adj u v := hairyK5DeltaAdj Δ u v = true
  symm := ⟨fun u v h => by
    simp only [hairyK5DeltaAdj, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
      decide_eq_true_eq] at h ⊢
    rcases h with ⟨hne, (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩⟩
    · exact ⟨hne.symm, Or.inl (Or.inl ⟨h2, h1⟩)⟩
    · exact ⟨hne.symm, Or.inr ⟨⟨h1, h2⟩, h3⟩⟩
    · exact ⟨hne.symm, Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)⟩⟩
  loopless := ⟨fun u h => by simp [hairyK5DeltaAdj] at h⟩

instance (Δ : ℕ) : DecidableRel (hairyK5Delta Δ).Adj :=
  fun u v => inferInstanceAs (Decidable (hairyK5DeltaAdj Δ u v = true))

def hairyK5DeltaEdges (Δ : ℕ) : Finset (Sym2 (Fin (5 * (Δ - 3)))) :=
  (hairyK5Delta Δ).edgeFinset

private lemma hairyK5Delta_adj_iff {Δ : ℕ} {u v : Fin (5 * (Δ - 3))} :
    (hairyK5Delta Δ).Adj u v ↔
      u ≠ v ∧ ((u.1 < 5 ∧ v.1 < 5) ∨
        (u.1 < 5 ∧ 5 ≤ v.1 ∧ v.1 % 5 = u.1) ∨
        (v.1 < 5 ∧ 5 ≤ u.1 ∧ u.1 % 5 = v.1)) := by
  change hairyK5DeltaAdj Δ u v = true ↔ _
  simp only [hairyK5DeltaAdj, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    decide_eq_true_eq, and_assoc, or_assoc]

private lemma card_lt5_fin (N : ℕ) (hN : 5 ≤ N) :
    (Finset.univ.filter fun v : Fin N => v.1 < 5).card = 5 := by
  refine (Finset.card_bij (fun (v : Fin N) hv => (⟨v.1, (Finset.mem_filter.mp hv).2⟩ : Fin 5))
    ?_ ?_ ?_).trans (by rw [Finset.card_univ, Fintype.card_fin])
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
  · intro b _
    exact ⟨⟨b.1, lt_of_lt_of_le b.2 hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩

private lemma hairyK5Delta_degree_core {Δ : ℕ} (hΔ : 5 ≤ Δ) {u : Fin (5 * (Δ - 3))}
    (hu : u.1 < 5) : (hairyK5Delta Δ).degree u = Δ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let A := Finset.univ.filter fun v : Fin (5 * (Δ - 3)) => v.1 < 5 ∧ v ≠ u
  let B := Finset.univ.filter fun v : Fin (5 * (Δ - 3)) => 5 ≤ v.1 ∧ v.1 % 5 = u.1
  have hAB : (hairyK5Delta Δ).neighborFinset u = A ∪ B := by
    ext v
    simp only [A, B, mem_neighborFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, hairyK5Delta_adj_iff]
    constructor
    · rintro ⟨hne, h⟩
      rcases h with ⟨_, hv5⟩ | ⟨_, hv5, hmod⟩ | ⟨hv5, hu5, _⟩
      · exact Or.inl ⟨hv5, hne.symm⟩
      · exact Or.inr ⟨hv5, hmod⟩
      · omega
    · rintro (⟨hv5, hvu⟩ | ⟨hv5, hmod⟩)
      · exact ⟨hvu.symm, Or.inl ⟨hu, hv5⟩⟩
      · exact ⟨fun heq => by subst heq; omega, Or.inr (Or.inl ⟨hu, hv5, hmod⟩)⟩
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB => by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvB
    omega
  have hA : A.card = 4 := by
    let u5 : Fin 5 := ⟨u.1, hu⟩
    have hbij : A.card = ((Finset.univ : Finset (Fin 5)).erase u5).card := by
      refine Finset.card_bij (fun v hv => ⟨v.1, (Finset.mem_filter.mp hv).2.1⟩) ?_ ?_ ?_
      · intro v hv
        have hv' := (Finset.mem_filter.mp hv).2
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, u5]
        intro h; exact hv'.2 (Fin.ext (Fin.mk.inj h))
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro b hb
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, u5] at hb
        refine ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2,
          fun h => hb (Fin.ext (Fin.mk.inj h))⟩, rfl⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ u5), Finset.card_univ, Fintype.card_fin]
  have hB : B.card = Δ - 4 := by
    have hbij : B.card = (Finset.univ : Finset (Fin (Δ - 4))).card := by
      refine Finset.card_bij (fun v hv => ⟨v.1 / 5 - 1, by
        have hv' := (Finset.mem_filter.mp hv).2
        have hlt : v.1 < 5 * (Δ - 3) := v.2
        have : v.1 / 5 < Δ - 3 := Nat.div_lt_iff_lt_mul (by omega) |>.mpr (by omega)
        have : 1 ≤ v.1 / 5 := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
        omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have ha1 : 1 ≤ a.1 / 5 := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
        have hb1 : 1 ≤ b.1 / 5 := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
        have hdiv : a.1 / 5 = b.1 / 5 := by have := Fin.mk.inj h; omega
        have haeq := Nat.div_add_mod a.1 5
        have hbeq := Nat.div_add_mod b.1 5
        exact Fin.ext (by omega)
      · intro q _
        have hlt : 5 * (q.1 + 1) + u.1 < 5 * (Δ - 3) := by omega
        have hmod : (5 * (q.1 + 1) + u.1) % 5 = u.1 := by omega
        have hdiv : (5 * (q.1 + 1) + u.1) / 5 - 1 = q.1 := by omega
        have hge5 : 5 ≤ 5 * (q.1 + 1) + u.1 := by omega
        refine ⟨⟨5 * (q.1 + 1) + u.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge5, hmod⟩, ?_⟩
        exact Fin.ext (by dsimp only; exact hdiv)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  rw [hAB, Finset.card_union_of_disjoint hdisj, hA, hB]
  omega

private lemma hairyK5Delta_degree_leaf {Δ : ℕ} (_hΔ : 5 ≤ Δ) {u : Fin (5 * (Δ - 3))}
    (hu : 5 ≤ u.1) : (hairyK5Delta Δ).degree u = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let u₀ : Fin (5 * (Δ - 3)) := ⟨u.1 % 5, by omega⟩
  have heq : (hairyK5Delta Δ).neighborFinset u = {u₀} := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_singleton, hairyK5Delta_adj_iff, Fin.ext_iff, u₀]
    constructor
    · rintro ⟨hne, h⟩
      rcases h with ⟨hu5, _⟩ | ⟨hu5, _, _⟩ | ⟨hv5, _, hmod⟩
      · omega
      · omega
      · exact hmod.symm
    · intro hv
      have hv5 : v.1 < 5 := by omega
      exact ⟨Fin.ext_iff.not.mpr (by omega), Or.inr (Or.inr ⟨hv5, hu, hv.symm⟩)⟩
  rw [heq, Finset.card_singleton]

private lemma hairyK5Delta_maxDegree {Δ : ℕ} (hΔ : 5 ≤ Δ) :
    (hairyK5Delta Δ).maxDegree = Δ := by
  refine le_antisymm ?_ ?_
  · unfold SimpleGraph.maxDegree
    cases hm : (Finset.image (fun v => (hairyK5Delta Δ).degree v) Finset.univ).max with
    | bot => simp
    | coe d =>
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.mem_of_max hm)
      have hdv : (hairyK5Delta Δ).degree v ≤ Δ := by
        by_cases hv5 : v.1 < 5
        · rw [hairyK5Delta_degree_core hΔ hv5]
        · rw [hairyK5Delta_degree_leaf hΔ (by omega)]; omega
      simpa [← hv] using hdv
  · let z : Fin (5 * (Δ - 3)) := ⟨0, by omega⟩
    calc Δ = (hairyK5Delta Δ).degree z := (hairyK5Delta_degree_core hΔ (by simp [z])).symm
      _ ≤ (hairyK5Delta Δ).maxDegree := (hairyK5Delta Δ).degree_le_maxDegree z

private lemma hairyK5Delta_c6free {Δ : ℕ} (hΔ : 5 ≤ Δ) :
    ¬∃ (u : Fin (5 * (Δ - 3))) (p : (hairyK5Delta Δ).Walk u u),
      p.IsCycle ∧ p.length = 6 := by
  rintro ⟨u, p, hp, hlen⟩
  have hlt5 : ∀ w ∈ p.support, w.1 < 5 := fun w hw => by
    obtain ⟨a, b, hab, hwa, hwb⟩ := isCycle_exists_two_adj hp hw
    by_contra hge
    have hwa' := hairyK5Delta_adj_iff.mp hwa
    have hwb' := hairyK5Delta_adj_iff.mp hwb
    have ha : a.1 = w.1 % 5 := by rcases hwa'.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ <;> omega
    have hb : b.1 = w.1 % 5 := by rcases hwb'.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ <;> omega
    exact hab (Fin.ext (by omega))
  let C₅ := Finset.univ.filter fun v : Fin (5 * (Δ - 3)) => v.1 < 5
  have hsub : p.support.tail.toFinset ⊆ C₅ := fun w hw => by
    rw [List.mem_toFinset] at hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt5 w (List.mem_of_mem_tail hw)⟩
  have hcard_tail : p.support.tail.toFinset.card = 6 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, p.length_support, hlen]
  have hC₅ : C₅.card = 5 := card_lt5_fin (5 * (Δ - 3)) (by omega)
  have hle := Finset.card_le_card hsub
  omega

private lemma hairyK5Delta_strongClique {Δ : ℕ} (_ : 5 ≤ Δ) :
    ∀ e₁ ∈ hairyK5DeltaEdges Δ, ∀ e₂ ∈ hairyK5DeltaEdges Δ,
      ∀ (he₁ : e₁ ∈ (hairyK5Delta Δ).edgeSet) (he₂ : e₂ ∈ (hairyK5Delta Δ).edgeSet),
      (hairyK5Delta Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2 := by
  intro e₁ _ e₂ _ he₁ he₂
  refine (strongAdj_iff_lineGraph_edist_le_two (hairyK5Delta Δ) ⟨e₁, he₁⟩ ⟨e₂, he₂⟩).mp ?_
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  rw [SimpleGraph.mem_edgeSet, hairyK5Delta_adj_iff] at he₁ he₂
  have pick : ∀ {u v : Fin (5 * (Δ - 3))},
      (u.1 < 5 ∧ v.1 < 5) ∨ (u.1 < 5 ∧ 5 ≤ v.1 ∧ v.1 % 5 = u.1) ∨ (v.1 < 5 ∧ 5 ≤ u.1 ∧ u.1 % 5 = v.1) →
      ∃ a ∈ s(u, v), a.1 < 5 := fun {u v} h => by
    rcases h with ⟨hu, _⟩ | ⟨hu, _⟩ | ⟨hv, _⟩
    · exact ⟨u, Sym2.mem_mk_left u v, hu⟩
    · exact ⟨u, Sym2.mem_mk_left u v, hu⟩
    · exact ⟨v, Sym2.mem_mk_right u v, hv⟩
  obtain ⟨a, ha1, ha5⟩ := pick he₁.2
  obtain ⟨b, hb2, hb5⟩ := pick he₂.2
  refine ⟨a, b, ha1, hb2, ?_⟩
  by_cases hab : a = b
  · exact Or.inl hab
  · exact Or.inr (hairyK5Delta_adj_iff.mpr ⟨hab, Or.inl ⟨ha5, hb5⟩⟩)

private lemma hairyK5Delta_edges_card {Δ : ℕ} (hΔ : 5 ≤ Δ) :
    (hairyK5DeltaEdges Δ).card = 5 * Δ - 10 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (hairyK5Delta Δ)
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (5 * (Δ - 3))))
    (fun v => v.1 < 5) (fun v => (hairyK5Delta Δ).degree v)).symm
  have h1 : ∑ v ∈ Finset.univ.filter (fun v : Fin (5 * (Δ - 3)) => v.1 < 5),
      (hairyK5Delta Δ).degree v = 5 * Δ := by
    rw [Finset.sum_congr rfl (fun v hv => hairyK5Delta_degree_core hΔ (Finset.mem_filter.mp hv).2),
      Finset.sum_const, smul_eq_mul, card_lt5_fin (5 * (Δ - 3)) (by omega)]
  have h2_card : (Finset.univ.filter fun v : Fin (5 * (Δ - 3)) => ¬v.1 < 5).card =
      5 * (Δ - 3) - 5 := by
    have hp := Finset.card_filter_add_card_filter_not (fun v : Fin (5 * (Δ - 3)) => v.1 < 5)
      (s := Finset.univ)
    rw [card_lt5_fin (5 * (Δ - 3)) (by omega), Finset.card_univ, Fintype.card_fin] at hp
    omega
  have h2 : ∑ v ∈ Finset.univ.filter (fun v : Fin (5 * (Δ - 3)) => ¬v.1 < 5),
      (hairyK5Delta Δ).degree v = 5 * (Δ - 3) - 5 := by
    rw [Finset.sum_congr rfl (fun v hv => hairyK5Delta_degree_leaf hΔ (by have := (Finset.mem_filter.mp hv).2; omega)),
      Finset.sum_const, h2_card, smul_eq_mul, mul_one]
  change (hairyK5Delta Δ).edgeFinset.card = 5 * Δ - 10
  omega

/-- Sharpness family at `7 ≤ Δ`: `hairyK5Delta Δ` has maximum degree `Δ`, is `C₆`-free,
    and realizes a strong clique of size `5 * Δ - 10`. -/
theorem hairyK5Delta_d7 (Δ : ℕ) (hΔ : 7 ≤ Δ) :
    (hairyK5Delta Δ).maxDegree = Δ ∧
      (¬∃ (u : Fin (5 * (Δ - 3))) (p : (hairyK5Delta Δ).Walk u u), p.IsCycle ∧ p.length = 6) ∧
      (∀ e ∈ hairyK5DeltaEdges Δ, e ∈ (hairyK5Delta Δ).edgeSet) ∧
      (∀ e₁ ∈ hairyK5DeltaEdges Δ, ∀ e₂ ∈ hairyK5DeltaEdges Δ,
        ∀ (he₁ : e₁ ∈ (hairyK5Delta Δ).edgeSet) (he₂ : e₂ ∈ (hairyK5Delta Δ).edgeSet),
        (hairyK5Delta Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
      (hairyK5DeltaEdges Δ).card = 5 * Δ - 10 ∧
      (hairyK5DeltaEdges Δ).card ≤ 5 * (hairyK5Delta Δ).maxDegree - 10 := by
  have h5 : 5 ≤ Δ := by omega
  have hmax := hairyK5Delta_maxDegree h5
  have hC6 := hairyK5Delta_c6free h5
  have hsub : ∀ e ∈ hairyK5DeltaEdges Δ, e ∈ (hairyK5Delta Δ).edgeSet := fun e he =>
    (hairyK5Delta Δ).mem_edgeFinset.mp he
  have hsc := hairyK5Delta_strongClique h5
  have hcard := hairyK5Delta_edges_card h5
  exact ⟨hmax, hC6, hsub, hsc, hcard,
    c6free_strongClique_le_fin_d7 (hairyK5Delta Δ) (by omega) le_rfl hC6 (hairyK5DeltaEdges Δ) hsub hsc⟩

/-- Concrete sharpness witness at `Δ = 7` on `Fin 20` (`|C| = 25 = 5 * 7 - 10`). -/
theorem hairyK5Delta7_concrete :
    (hairyK5Delta 7).maxDegree = 7 ∧
      (hairyK5DeltaEdges 7).card = 25 ∧
      (hairyK5DeltaEdges 7).card ≤ 5 * (hairyK5Delta 7).maxDegree - 10 := by
  obtain ⟨hmax, _, _, _, hcard, hle⟩ := hairyK5Delta_d7 7 (by decide)
  exact ⟨hmax, hcard, hle⟩

/-- Concrete sharpness witness at `Δ = 8` on `Fin 25` (`|C| = 30 = 5 * 8 - 10`). -/
theorem hairyK5Delta8_concrete :
    (hairyK5Delta 8).maxDegree = 8 ∧
      (hairyK5DeltaEdges 8).card = 30 ∧
      (hairyK5DeltaEdges 8).card ≤ 5 * (hairyK5Delta 8).maxDegree - 10 := by
  obtain ⟨hmax, _, _, _, hcard, hle⟩ := hairyK5Delta_d7 8 (by decide)
  exact ⟨hmax, hcard, hle⟩

/-- Non-vacuity check on `Fin 0` (empty graph). -/
theorem empty_graph_nonvacuity_d7 :
    (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ 7 ∧ (∅ : Finset (Sym2 (Fin 0))).card ≤ 5 * 7 - 10 := by
  have hmax : (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ 7 := by decide
  have hle := c6free_strongClique_le_fin_d7 (⊥ : SimpleGraph (Fin 0)) (Δ := 7)
    (by decide) hmax (fun ⟨u, _⟩ => u.elim0) ∅ (by simp) (by simp)
  exact ⟨hmax, hle⟩

def f1Witness6Adj (u v : Fin 6) : Bool :=
  u != v && ((u.1 = 0 && v.1 < 5) || (v.1 = 0 && u.1 < 5) ||
    (u.1 = 1 && v.1 = 2) || (u.1 = 2 && v.1 = 1) ||
    (u.1 = 2 && v.1 = 3) || (u.1 = 3 && v.1 = 2) ||
    (u.1 = 3 && v.1 = 4) || (u.1 = 4 && v.1 = 3) ||
    (u.1 = 5 && v.1 = 0) || (v.1 = 5 && u.1 = 0))

def f1Witness6 : SimpleGraph (Fin 6) where
  Adj u v := f1Witness6Adj u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

instance : DecidableRel f1Witness6.Adj :=
  fun u v => inferInstanceAs (Decidable (f1Witness6Adj u v = true))

def f1Witness6Edges : Finset (Sym2 (Fin 6)) := f1Witness6.edgeFinset
def f1C₀ : Finset (Fin 6) := {0, 1, 2, 3, 4}

private lemma f1Witness6_mem_edgeSet :
    ∀ e ∈ f1Witness6Edges, e ∈ f1Witness6.edgeSet := fun _ he =>
  f1Witness6.mem_edgeFinset.mp he

private lemma f1Witness6_nbr5 : ∀ x : Fin 6, f1Witness6.Adj 5 x → x = 0 := by decide

private lemma f1Witness6_isC6Free : IsC6Free f1Witness6 := by
  rintro ⟨u, p, hp, hlen⟩
  have hnot5 : ∀ w ∈ p.support, w ≠ 5 := fun w hw h5 => by
    subst h5
    obtain ⟨a, b, hab, ha, hb⟩ := isCycle_exists_two_adj hp hw
    exact hab ((f1Witness6_nbr5 a ha).trans (f1Witness6_nbr5 b hb).symm)
  have hsub : p.support.tail.toFinset ⊆ f1C₀ := fun w hw => by
    rw [List.mem_toFinset] at hw
    have hne5 := hnot5 w (List.mem_of_mem_tail hw)
    fin_cases w <;> simp [f1C₀] at hne5 ⊢
  have hcard_tail : p.support.tail.toFinset.card = 6 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, p.length_support, hlen]
  have hC5 : f1C₀.card = 5 := by decide
  have := Finset.card_le_card hsub
  omega

private lemma f1Witness6_deg_le7 : ∀ v : Fin 6, f1Witness6.degree v ≤ 7 := by decide

private lemma f1Witness6_strong :
    ∀ u₁ v₁ u₂ v₂ : Fin 6, f1Witness6.Adj u₁ v₁ → f1Witness6.Adj u₂ v₂ →
      u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂ ∨
        f1Witness6.Adj u₁ u₂ ∨ f1Witness6.Adj u₁ v₂ ∨ f1Witness6.Adj v₁ u₂ ∨ f1Witness6.Adj v₁ v₂ := by
  decide

section ClassicalSanity

open scoped Classical

/-- Non-vacuity witness for `extR3_F1_props` & `extR3_forbidden_d7` at `Δ = 7`: explicit
    `Fin 6` graph containing `F₁` on `C₀ = {0, 1, 2, 3, 4}` with external edge `(5, 0)`. -/
theorem f1Witness6_d7 :
    f1C₀.card = 5 ∧ f1C₀ = Finset.univ.filter (fun x : Fin 6 => x.1 < 5) ∧
      ContainsF1 f1Witness6 f1C₀ ∧ ExtR3Props f1Witness6 f1C₀ ∧ IsC6Free f1Witness6 ∧
      f1Witness6Edges.card ≤ 5 * 7 - 10 := by
  have hC₀_card : f1C₀.card = 5 := by decide
  have hC₀_filt : f1C₀ = Finset.univ.filter (fun x : Fin 6 => x.1 < 5) := by
    ext x; simp [f1C₀]; omega
  have hF1 : ContainsF1 f1Witness6 f1C₀ :=
    ⟨0, by simp [f1C₀], 1, by simp [f1C₀], 2, by simp [f1C₀], 3, by simp [f1C₀],
      4, by simp [f1C₀], by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩
  have hext : ExtR3Props f1Witness6 f1C₀ := extR3_F1_props f1Witness6 hC₀_card hF1
  have hC6 : IsC6Free f1Witness6 := f1Witness6_isC6Free
  have hsub := f1Witness6_mem_edgeSet
  have hS : IsStrongCliqueSet f1Witness6 f1Witness6Edges := by
    refine ⟨hsub, fun e₁ he₁ e₂ he₂ => ?_⟩
    have h1 := hsub e₁ he₁; have h2 := hsub e₂ he₂
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    rw [SimpleGraph.mem_edgeSet] at h1 h2
    rcases f1Witness6_strong u₁ v₁ u₂ v₂ h1 h2 with h | h | h | h | h | h | h | h
    · exact ⟨u₁, u₂, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _, Or.inl h⟩
    · exact ⟨u₁, v₂, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, Or.inl h⟩
    · exact ⟨v₁, u₂, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _, Or.inl h⟩
    · exact ⟨v₁, v₂, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _, Or.inl h⟩
    · exact ⟨u₁, u₂, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _, Or.inr h⟩
    · exact ⟨u₁, v₂, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, Or.inr h⟩
    · exact ⟨v₁, u₂, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _, Or.inr h⟩
    · exact ⟨v₁, v₂, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _, Or.inr h⟩
  have hdeg7_cl : ∀ (v : Fin 6) (inst : Fintype ↑(f1Witness6.neighborSet v)),
      @SimpleGraph.degree (Fin 6) f1Witness6 v inst ≤ 7 := fun v inst => by
    convert f1Witness6_deg_le7 v
  have hdel0 : (delGraph (edgeInducedGraph f1Witness6 f1Witness6Edges hS.1) f1C₀).edgeFinset.card = 0 := by
    have hnot5 : ∀ z : Fin 6, z ∉ f1C₀ → z = 5 := by decide
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with | _ x y =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have hx := x.2.2
    have hy := y.2.2
    have hxy : x.1 ≠ y.1 := fun h => (delGraph _ _).ne_of_adj he (Subtype.ext h)
    exact hxy ((hnot5 x.1 hx).trans (hnot5 y.1 hy).symm)
  have hcard_le := case_U_eq_5_d7_of_del0 f1Witness6 (by decide : 7 ≤ 7) (fun v => hdeg7_cl v _)
    hC6 hS hC₀_card hdel0
  exact ⟨hC₀_card, hC₀_filt, hF1, hext, hC6, hcard_le⟩

/-- Explicit check connecting `f1Witness6` (`¬ IsExtR3Free`) with `extR3_forbidden_d7`. -/
theorem extR3_forbidden_nonvacuity_d7 :
    ¬ IsExtR3Free f1Witness6 ∧
      (∀ (S : Finset (Sym2 (Fin 6))) (hS : IsStrongCliqueSet f1Witness6 S),
        5 * 7 - 9 ≤ S.card → IsExtR3Free (edgeInducedGraph f1Witness6 S hS.1)) := by
  have hC₀_card : f1C₀.card = 5 := by decide
  have hF1 : ContainsF1 f1Witness6 f1C₀ :=
    ⟨0, by simp [f1C₀], 1, by simp [f1C₀], 2, by simp [f1C₀], 3, by simp [f1C₀],
      4, by simp [f1C₀], by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩
  have hnot_ext : ¬ IsExtR3Free f1Witness6 := fun h => (h f1C₀ hC₀_card).2.1 hF1
  have hdeg7_cl : ∀ (v : Fin 6) (inst : Fintype ↑(f1Witness6.neighborSet v)),
      @SimpleGraph.degree (Fin 6) f1Witness6 v inst ≤ 7 := fun v inst => by
    convert f1Witness6_deg_le7 v
  refine ⟨hnot_ext, fun S hS hS_lb =>
    extR3_forbidden_d7 f1Witness6 (by decide : 7 ≤ 7) (fun v => hdeg7_cl v _) f1Witness6_isC6Free hS hS_lb⟩

end ClassicalSanity

end LD7

#print axioms LD7.hairyK5Delta_d7
#print axioms LD7.hairyK5Delta7_concrete
#print axioms LD7.hairyK5Delta8_concrete
#print axioms LD7.empty_graph_nonvacuity_d7
#print axioms LD7.f1Witness6_d7
#print axioms LD7.extR3_forbidden_nonvacuity_d7