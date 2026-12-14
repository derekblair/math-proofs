module

public import D6.Core.Reduction

/-!
# D6.HairyK5_D6_Core

Unconditional sharpness lower bound (`k = 3, Δ = 6`) via the 15-vertex hairy `K₅`
graph `H_{3,6}` (`hairyK5Graph6 : SimpleGraph (Fin 15)`):
- core `K₅ = {0, 1, 2, 3, 4}` plus 2 pendant leaves `5 + c, 10 + c` per core vertex `c < 5`,
- `MaxDegreeLe hairyK5Graph6 6` (`degree = 6` on core, `1` on leaves),
- `IsStrongClique hairyK5Graph6 hairyK5Graph6.edgeFinset 20`,
- `C6Free hairyK5Graph6` (`degree ≥ 2 ⇒ core < 5`, impossible injection `Fin 6 → Fin 5`).
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

/-- Adjacency predicate on `Fin 15` for the hairy `K₅` graph `H_{3,6}`:
    core `K₅` on `{0,1,2,3,4}` plus pendant leaves `{5+c, 10+c}` per core vertex `c`. -/
def hairyK5Adj6 (u v : Fin 15) : Prop :=
  (u.1 < 5 ∧ v.1 < 5 ∧ u ≠ v) ∨
  (u.1 < 5 ∧ (v.1 = u.1 + 5 ∨ v.1 = u.1 + 10)) ∨
  (v.1 < 5 ∧ (u.1 = v.1 + 5 ∨ u.1 = v.1 + 10))

/-- Explicit 15-vertex hairy `K₅` graph `H_{3,6}`. -/
def hairyK5Graph6 : SimpleGraph (Fin 15) where
  Adj := hairyK5Adj6
  symm := ⟨by
    rintro u v (⟨hu, hv, hne⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact Or.inl ⟨hv, hu, hne.symm⟩
    · exact Or.inr (Or.inr ⟨hu, hv⟩)
    · exact Or.inr (Or.inl ⟨hv, hu⟩)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, _, hne⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact hne rfl
    · omega
    · omega⟩

private lemma hairyK5Graph6_deg_leaf {v : Fin 15} (hv : 5 ≤ v.1) :
    hairyK5Graph6.degree v = 1 := by
  let c : Fin 15 := ⟨v.1 % 5, by omega⟩
  have hnf : hairyK5Graph6.neighborFinset v = {c} := by
    ext w
    rw [hairyK5Graph6.mem_neighborFinset, Finset.mem_singleton]
    change hairyK5Adj6 v w ↔ w = c
    constructor
    · intro h
      rcases h with ⟨hv5, _, _⟩ | ⟨hv5, _⟩ | ⟨hw5, hvw⟩
      · omega
      · omega
      · apply Fin.ext
        dsimp [c]
        omega
    · intro rfl
      refine Or.inr (Or.inr ⟨by dsimp [c]; omega, ?_⟩)
      dsimp [c]
      omega
  rw [← hairyK5Graph6.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]

private lemma hairyK5Graph6_core_card :
    (Finset.univ.filter fun w : Fin 15 => w.1 < 5).card = 5 := by
  have hbij : (Finset.univ : Finset (Fin 5)).card =
      (Finset.univ.filter fun w : Fin 15 => w.1 < 5).card :=
    Finset.card_bij (fun (i : Fin 5) _ => (⟨i.1, by omega⟩ : Fin 15))
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) h))
      (fun w hw => ⟨⟨w.1, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  rw [← hbij, Finset.card_fin]

private lemma hairyK5Graph6_deg_core {v : Fin 15} (hv : v.1 < 5) :
    hairyK5Graph6.degree v = 6 := by
  let coreSet : Finset (Fin 15) := Finset.univ.filter fun w : Fin 15 => w.1 < 5
  let coreRest : Finset (Fin 15) := coreSet.erase v
  let l1 : Fin 15 := ⟨v.1 + 5, by omega⟩
  let l2 : Fin 15 := ⟨v.1 + 10, by omega⟩
  let leaves : Finset (Fin 15) := {l1, l2}
  have hnf : hairyK5Graph6.neighborFinset v = coreRest ∪ leaves := by
    ext w
    rw [hairyK5Graph6.mem_neighborFinset, Finset.mem_union, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    change hairyK5Adj6 v w ↔ (w ≠ v ∧ (w ∈ Finset.univ ∧ w.1 < 5)) ∨ (w = l1 ∨ w = l2)
    constructor
    · rintro (⟨_, hw5, hne⟩ | ⟨_, hvw⟩ | ⟨hw5, hvu⟩)
      · exact Or.inl ⟨hne.symm, Finset.mem_univ _, hw5⟩
      · rcases hvw with h5 | h10
        · exact Or.inr (Or.inl (Fin.ext h5))
        · exact Or.inr (Or.inr (Fin.ext h10))
      · omega
    · rintro (⟨hne, _, hw5⟩ | rfl | rfl)
      · exact Or.inl ⟨hv, hw5, hne.symm⟩
      · exact Or.inr (Or.inl ⟨hv, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨hv, Or.inr rfl⟩)
  have hdisj : Disjoint coreRest leaves := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    have hw5 : w.1 < 5 := (Finset.mem_filter.mp (Finset.mem_erase.mp hw1).2).2
    simp only [leaves, Finset.mem_insert, Finset.mem_singleton] at hw2
    rcases hw2 with rfl | rfl <;> dsimp [l1, l2] at hw5 <;> omega
  have hcore_card : coreRest.card = 4 := by
    have hv_in : v ∈ coreSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    rw [Finset.card_erase_of_mem hv_in, hairyK5Graph6_core_card]
  have hleaves_card : leaves.card = 2 := by
    rw [Finset.card_pair (Fin.ne_of_val_ne (by dsimp [l1, l2]; omega))]
  rw [← hairyK5Graph6.card_neighborFinset_eq_degree, hnf,
    Finset.card_union_of_disjoint hdisj, hcore_card, hleaves_card]

/-- `H_{3,6}` has maximum degree `≤ 6`. -/
theorem hairyK5Graph6_maxDegreeLe : MaxDegreeLe hairyK5Graph6 6 := fun v => by
  by_cases hv : v.1 < 5
  · rw [hairyK5Graph6_deg_core hv]
  · rw [hairyK5Graph6_deg_leaf (by omega)]; omega

/-- `H_{3,6}` has exactly `20` edges. -/
theorem hairyK5Graph6_edges_card : hairyK5Graph6.edgeFinset.card = 20 := by
  have hs := hairyK5Graph6.sum_degrees_eq_twice_card_edges
  have hpart : ∑ v : Fin 15, hairyK5Graph6.degree v =
      (∑ v ∈ Finset.univ.filter (fun w : Fin 15 => w.1 < 5), hairyK5Graph6.degree v) +
      (∑ v ∈ Finset.univ.filter (fun w : Fin 15 => ¬ w.1 < 5), hairyK5Graph6.degree v) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hc_sum : (∑ v ∈ Finset.univ.filter (fun w : Fin 15 => w.1 < 5), hairyK5Graph6.degree v) = 30 := by
    rw [Finset.sum_congr rfl (fun v hv => hairyK5Graph6_deg_core (Finset.mem_filter.mp hv).2),
      Finset.sum_const, smul_eq_mul, hairyK5Graph6_core_card]
  have hl_card : (Finset.univ.filter (fun w : Fin 15 => ¬ w.1 < 5)).card = 10 := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 15))) (p := fun w : Fin 15 => w.1 < 5)
    rw [Finset.card_fin, hairyK5Graph6_core_card] at hsplit
    omega
  have hl_sum : (∑ v ∈ Finset.univ.filter (fun w : Fin 15 => ¬ w.1 < 5), hairyK5Graph6.degree v) = 10 := by
    rw [Finset.sum_congr rfl (fun v hv => hairyK5Graph6_deg_leaf (by
        have := (Finset.mem_filter.mp hv).2; omega)),
      Finset.sum_const, smul_eq_mul, hl_card, mul_one]
  omega

/-- The 20-edge set of `H_{3,6}` forms a strong clique of cardinality `20`. -/
theorem hairyK5Graph6_strongClique :
    IsStrongClique hairyK5Graph6 hairyK5Graph6.edgeFinset 20 := by
  refine ⟨by rw [hairyK5Graph6_edges_card], fun e he => (hairyK5Graph6.mem_edgeFinset).mp he, ?_⟩
  have hcore_ep : ∀ e ∈ hairyK5Graph6.edgeFinset, ∃ x ∈ e, x.1 < 5 := by
    intro e he
    obtain ⟨u, v, rfl⟩ := sym2_exists_pair e
    have hadj : hairyK5Adj6 u v := (hairyK5Graph6.mem_edgeFinset).mp he
    rcases hadj with ⟨hu, _, _⟩ | ⟨hu, _⟩ | ⟨hv, _⟩
    · exact ⟨u, Sym2.mem_mk_left u v, hu⟩
    · exact ⟨u, Sym2.mem_mk_left u v, hu⟩
    · exact ⟨v, Sym2.mem_mk_right u v, hv⟩
  intro e₁ he₁ e₂ he₂
  obtain ⟨x, hx1, hx5⟩ := hcore_ep e₁ he₁
  obtain ⟨y, hy2, hy5⟩ := hcore_ep e₂ he₂
  refine ⟨x, y, hx1, hy2, ?_⟩
  by_cases hxy : x = y
  · exact Or.inl hxy
  · exact Or.inr (Or.inl ⟨hx5, hy5, hxy⟩)

/-- `H_{3,6}` is `C₆`-free (`2 ≤ degree` forces vertices into the 5-vertex core). -/
theorem hairyK5Graph6_c6Free : C6Free hairyK5Graph6 := by
  rintro ⟨f, hf_inj, hf_adj⟩
  have hprev : ∀ i : Fin 6, ∃ j₁ j₂ : Fin 6, j₁ ≠ j₂ ∧
      hairyK5Graph6.Adj (f i) (f j₁) ∧ hairyK5Graph6.Adj (f i) (f j₂) := by
    intro i
    let prev : Fin 6 := ⟨(i.1 + 5) % 6, Nat.mod_lt _ (by decide)⟩
    let next : Fin 6 := ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩
    have hpn : prev ≠ next := by fin_cases i <;> decide
    have hid : (⟨(prev.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = i := by
      fin_cases i <;> decide
    refine ⟨prev, next, hpn, ?_, hf_adj i⟩
    have hp := hf_adj prev
    rw [hid] at hp
    exact hp.symm
  have hcore : ∀ i : Fin 6, (f i).1 < 5 := by
    intro i
    obtain ⟨j₁, j₂, hj, ha1, ha2⟩ := hprev i
    have hdeg2 : 2 ≤ hairyK5Graph6.degree (f i) := by
      rw [← hairyK5Graph6.card_neighborFinset_eq_degree]
      refine Finset.one_lt_card.mpr ⟨f j₁, (hairyK5Graph6.mem_neighborFinset _ _).mpr ha1,
        f j₂, (hairyK5Graph6.mem_neighborFinset _ _).mpr ha2, fun h => hj (hf_inj h)⟩
    by_contra hge
    have hdeg1 := hairyK5Graph6_deg_leaf (v := f i) (by omega)
    omega
  let g : Fin 6 → Fin 5 := fun i => ⟨(f i).1, hcore i⟩
  have hg_inj : Function.Injective g := fun i j hij =>
    hf_inj (Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) hij))
  have hle := Fintype.card_le_of_injective g hg_inj
  simp only [Fintype.card_fin] at hle
  omega

end

end D6
