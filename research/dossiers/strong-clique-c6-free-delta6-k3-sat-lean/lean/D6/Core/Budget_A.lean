module

public import D6.Core.Reduction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith

/-!
# D6.Core.Budget_A

Partition sets `S_set`, `O_set`, double-counting helpers, and budget counters
`a_S`, `s_S`, `edgesMeetR0`, `nonCliqueR0`, `k11_count`, `b_all` on `ReducedWitness`.
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

noncomputable def S_set {Δ T : ℕ} (w : ReducedWitness Δ T) : Finset (Fin w.n') :=
  Finset.univ.filter fun s => 2 ≤ s.1 ∧ s.1 < w.r₀

noncomputable def O_set {Δ T : ℕ} (w : ReducedWitness Δ T) : Finset (Fin w.n') :=
  Finset.univ.filter fun o => w.r₀ ≤ o.1

lemma mem_S_set {Δ T : ℕ} {w : ReducedWitness Δ T} {s : Fin w.n'} :
    s ∈ S_set w ↔ 2 ≤ s.1 ∧ s.1 < w.r₀ := by
  simp [S_set]

lemma mem_O_set {Δ T : ℕ} {w : ReducedWitness Δ T} {o : Fin w.n'} :
    o ∈ O_set w ↔ w.r₀ ≤ o.1 := by
  simp [O_set]

lemma S_set_card {Δ T : ℕ} (w : ReducedWitness Δ T) : (S_set w).card = w.r₀ - 2 := by
  have hr₀_le := w.hr₀_le_n'
  have hr₀_ge := w.hr₀_ge
  have hinj : (Finset.Ico 2 w.r₀).image (fun i =>
      if h : i < w.n' then ⟨i, h⟩ else ⟨0, by omega⟩) = S_set w := by
    ext v
    simp only [S_set, Finset.mem_image, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hlt : i < w.n' := by omega
      simp [hlt, hi]
    · rintro ⟨h1, h2⟩
      exact ⟨v.1, ⟨h1, h2⟩, by simp [v.isLt]⟩
  rw [← hinj, Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    have ha' : a < w.n' := by omega
    have hb' : b < w.n' := by omega
    simp only [dif_pos ha', dif_pos hb', Fin.mk.injEq] at hab
    exact hab

lemma O_set_card {Δ T : ℕ} (w : ReducedWitness Δ T) : (O_set w).card = w.n' - w.r₀ := by
  have hr₀_le := w.hr₀_le_n'
  have hr₀_ge := w.hr₀_ge
  have hinj : (Finset.Ico w.r₀ w.n').image (fun i =>
      if h : i < w.n' then ⟨i, h⟩ else ⟨0, by omega⟩) = O_set w := by
    ext v
    simp only [O_set, Finset.mem_image, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and]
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

lemma S_O_disjoint {Δ T : ℕ} (w : ReducedWitness Δ T) : Disjoint (S_set w) (O_set w) := by
  rw [Finset.disjoint_left]
  intro v hvS hvO
  rw [mem_S_set] at hvS
  rw [mem_O_set] at hvO
  omega

noncomputable def a_S {Δ T : ℕ} (w : ReducedWitness Δ T) : ℕ :=
  (w.G'.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S_set w).card

noncomputable def s_S (Δ : ℕ) {T : ℕ} (w : ReducedWitness Δ T) : ℕ :=
  ∑ s ∈ S_set w, (Δ - w.G'.degree s)

noncomputable def edgesMeetR0 {Δ T : ℕ} (w : ReducedWitness Δ T) : Finset (Sym2 (Fin w.n')) :=
  w.G'.edgeFinset.filter fun e => ∃ v ∈ e, v.1 < w.r₀

noncomputable def nonCliqueR0 {Δ T : ℕ} (w : ReducedWitness Δ T) : ℕ :=
  (edgesMeetR0 w \ w.C').card

noncomputable def k11_count {Δ T : ℕ} (w : ReducedWitness Δ T) : ℕ :=
  (w.G'.neighborFinset ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ ∩
   w.G'.neighborFinset ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩).card

noncomputable def b_all {Δ T : ℕ} (w : ReducedWitness Δ T) : ℕ :=
  (w.G'.edgeFinset.filter fun e => (∃ s ∈ S_set w, s ∈ e) ∧ (∃ o ∈ O_set w, o ∈ e)).card

noncomputable def degS_O {Δ T : ℕ} (w : ReducedWitness Δ T) (s : Fin w.n') : ℕ :=
  (w.G'.neighborFinset s ∩ O_set w).card

noncomputable def degO_S {Δ T : ℕ} (w : ReducedWitness Δ T) (o : Fin w.n') : ℕ :=
  (w.G'.neighborFinset o ∩ S_set w).card

lemma double_count_bipartite {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) :
    (∑ a ∈ A, ∑ _b ∈ B.filter (fun b => R a b), 1) =
      ∑ b ∈ B, ∑ _a ∈ A.filter (fun a => R a b), 1 := by
  have h1 : ∀ a ∈ A, (∑ _b ∈ B.filter (fun b => R a b), (1 : ℕ)) =
      ∑ b ∈ B, if R a b then 1 else 0 := fun a _ => by simp
  have h2 : ∀ b ∈ B, (∑ _a ∈ A.filter (fun a => R a b), (1 : ℕ)) =
      ∑ a ∈ A, if R a b then 1 else 0 := fun b _ => by simp
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  exact Finset.sum_comm

lemma sum_degO_S_eq_b_all {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (∑ o ∈ O_set w, degO_S w o) = b_all w := by
  let E_SO := w.G'.edgeFinset.filter fun e => (∃ s ∈ S_set w, s ∈ e) ∧ (∃ o ∈ O_set w, o ∈ e)
  have hdisj : ∀ s ∈ S_set w, ∀ o ∈ O_set w, s ≠ o := by
    intro s hs o ho h
    subst h
    exact (Finset.disjoint_left.mp (S_O_disjoint w)) hs ho
  have hO_eq : ∀ o ∈ O_set w, degO_S w o = (E_SO.filter fun e => o ∈ e).card := by
    intro o ho
    refine Finset.card_bij (fun s _ => s(s, o)) ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_inter.mp hs with ⟨hsN, hsS⟩
      rw [SimpleGraph.mem_neighborFinset] at hsN
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hsN.symm,
          ⟨s, hsS, Sym2.mem_mk_left s o⟩, ⟨o, ho, Sym2.mem_mk_right s o⟩⟩,
         Sym2.mem_mk_right s o⟩
    · intro s₁ _ s₂ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exact h1.trans h2
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heSO, hoe⟩
      rcases Finset.mem_filter.mp heSO with ⟨heG, ⟨s, hsS, hse⟩, _⟩
      obtain ⟨a, b, rfl⟩ := sym2_exists_pair e
      have hadj : w.G'.Adj a b := (w.G'.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp heG)
      have hs_ne_o : s ≠ o := hdisj _ hsS _ ho
      simp only [Sym2.mem_iff] at hse hoe
      rcases hse with rfl | rfl <;> rcases hoe with rfl | rfl
      · exact absurd rfl hs_ne_o
      · exact ⟨s, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o s).mpr hadj.symm, hsS⟩, rfl⟩
      · exact ⟨s, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o s).mpr hadj, hsS⟩, Sym2.eq_swap⟩
      · exact absurd rfl hs_ne_o
  have hE_eq : ∀ e ∈ E_SO, ((O_set w).filter fun o => o ∈ e).card = 1 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨_, ⟨s, hsS, hse⟩, ⟨o, hoO, hoe⟩⟩
    obtain ⟨a, b, rfl⟩ := sym2_exists_pair e
    have hs_ne_o : s ≠ o := hdisj _ hsS _ hoO
    have hsub : (O_set w).filter (fun z => z ∈ s(a, b)) ⊆ {o} := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzO, hzm⟩
      simp only [Sym2.mem_iff] at hse hoe hzm
      rw [Finset.mem_singleton]
      rcases hse with rfl | rfl <;> rcases hoe with rfl | rfl
      · exact absurd rfl hs_ne_o
      · rcases hzm with rfl | rfl
        · exact absurd rfl (hdisj _ hsS _ hzO)
        · rfl
      · rcases hzm with rfl | rfl
        · rfl
        · exact absurd rfl (hdisj _ hsS _ hzO)
      · exact absurd rfl hs_ne_o
    have h1 : ({o} : Finset (Fin w.n')) ⊆ (O_set w).filter (fun z => z ∈ s(a, b)) := by
      intro z hz
      rw [Finset.mem_singleton] at hz
      subst hz
      exact Finset.mem_filter.mpr ⟨hoO, hoe⟩
    exact le_antisymm ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton o))
      ((Finset.card_singleton o).symm.le.trans (Finset.card_le_card h1))
  calc ∑ o ∈ O_set w, degO_S w o
      = ∑ o ∈ O_set w, (E_SO.filter fun e => o ∈ e).card := Finset.sum_congr rfl hO_eq
    _ = ∑ o ∈ O_set w, ∑ _e ∈ E_SO.filter fun e => o ∈ e, 1 :=
        Finset.sum_congr rfl fun o _ => by simp
    _ = ∑ e ∈ E_SO, ∑ _o ∈ (O_set w).filter fun o => o ∈ e, 1 := by
        convert double_count_bipartite (O_set w) E_SO (fun o e => o ∈ e)
    _ = ∑ e ∈ E_SO, ((O_set w).filter fun o => o ∈ e).card :=
        Finset.sum_congr rfl fun e _ => by simp
    _ = ∑ _e ∈ E_SO, 1 := Finset.sum_congr rfl hE_eq
    _ = E_SO.card := by simp
    _ = b_all w := rfl

lemma sum_degS_O_eq_b_all {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (∑ s ∈ S_set w, degS_O w s) = b_all w := by
  have hbij : ∑ s ∈ S_set w, degS_O w s = ∑ o ∈ O_set w, degO_S w o := by
    have h1 : ∀ s ∈ S_set w, degS_O w s =
        ∑ _o ∈ (O_set w).filter fun o => w.G'.Adj s o, 1 := fun s _ => by
      simp only [degS_O, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext o; simp [SimpleGraph.mem_neighborFinset, and_comm]
    have h2 : ∀ o ∈ O_set w, degO_S w o =
        ∑ _s ∈ (S_set w).filter fun s => w.G'.Adj s o, 1 := fun o _ => by
      simp only [degO_S, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext s; simp [SimpleGraph.mem_neighborFinset, adj_comm, and_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    exact double_count_bipartite (S_set w) (O_set w) (fun s o => w.G'.Adj s o)
  exact hbij.trans (sum_degO_S_eq_b_all w)

lemma sum_S_deg_S_eq_twice_aS {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (∑ s ∈ S_set w, (w.G'.neighborFinset s ∩ S_set w).card) = 2 * a_S w := by
  let E_S := w.G'.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S_set w
  have hs_eq : ∀ s ∈ S_set w, (w.G'.neighborFinset s ∩ S_set w).card =
      (E_S.filter fun e => s ∈ e).card := by
    intro s hs
    refine Finset.card_bij (fun t _ => s(s, t)) ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_inter.mp ht with ⟨htN, htS⟩
      rw [SimpleGraph.mem_neighborFinset] at htN
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr htN, fun v hv => ?_⟩, Sym2.mem_mk_left s t⟩
      simp only [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> assumption
    · intro t₁ _ t₂ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heES, hse⟩
      rcases Finset.mem_filter.mp heES with ⟨heG, hall⟩
      obtain ⟨a, b, rfl⟩ := sym2_exists_pair e
      have hadj : w.G'.Adj a b := (w.G'.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp heG)
      simp only [Sym2.mem_iff] at hse
      rcases hse with rfl | rfl
      · exact ⟨b, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset s b).mpr hadj,
          hall b (Sym2.mem_mk_right s b)⟩, rfl⟩
      · exact ⟨a, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset s a).mpr hadj.symm,
          hall a (Sym2.mem_mk_left a s)⟩, Sym2.eq_swap⟩
  have he_eq : ∀ e ∈ E_S, ((S_set w).filter fun s => s ∈ e).card = 2 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, hall⟩
    obtain ⟨a, b, rfl⟩ := sym2_exists_pair e
    have hadj : w.G'.Adj a b := (w.G'.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp heG)
    have hne : a ≠ b := w.G'.ne_of_adj hadj
    have hfilt : (S_set w).filter (fun s => s ∈ s(a, b)) = {a, b} := by
      ext s
      simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨hall s (Sym2.mem_iff.mpr h), h⟩⟩
    rw [hfilt, Finset.card_pair hne]
  calc ∑ s ∈ S_set w, (w.G'.neighborFinset s ∩ S_set w).card
      = ∑ s ∈ S_set w, (E_S.filter fun e => s ∈ e).card := Finset.sum_congr rfl hs_eq
    _ = ∑ s ∈ S_set w, ∑ _e ∈ E_S.filter fun e => s ∈ e, 1 :=
        Finset.sum_congr rfl fun s _ => by simp
    _ = ∑ e ∈ E_S, ∑ _s ∈ (S_set w).filter fun s => s ∈ e, 1 := by
        convert double_count_bipartite (S_set w) E_S fun s e => s ∈ e
    _ = ∑ e ∈ E_S, ((S_set w).filter fun s => s ∈ e).card :=
        Finset.sum_congr rfl fun e _ => by simp
    _ = ∑ _e ∈ E_S, 2 := Finset.sum_congr rfl he_eq
    _ = 2 * E_S.card := by simp [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ = 2 * a_S w := rfl

lemma reduced_regular_at_two_delta {Δ T : ℕ} (w : ReducedWitness Δ T)
    (hr₀ : w.r₀ = 2 * Δ) (v : Fin w.n') : w.G'.degree v = Δ := by
  have hmin := reduced_min_degree w v
  have hmax := w.hmaxDeg v
  omega

end

end D6
