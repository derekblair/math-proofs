import MathProofs.StrongCliqueBound.KGen.CycleInterp_Perm
import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# KGen.HamAvg

Hamiltonian cycle weight averaging (`Lemma 7.1`): computes the exact sum of
`hamWt hn w π` over all permutations `π : Equiv.Perm (Fin n)` using 2-transitivity
of `Equiv.Perm (Fin n)` via two transpositions (avoiding `GroupTheory.Perm.Fin`),
and derives pigeonhole lower bounds for `SimpleGraph (Fin n)` weights.
-/

namespace KGen

section

private def swap2 {n : ℕ} (a b : Fin n) : Equiv.Perm (Fin n) where
  toFun x := if x = a then b else if x = b then a else x
  invFun x := if x = a then b else if x = b then a else x
  left_inv x := by by_cases ha : x = a <;> by_cases hb : x = b <;> simp [ha, hb]
  right_inv x := by by_cases ha : x = a <;> by_cases hb : x = b <;> simp [ha, hb]

private lemma swap2_left {n : ℕ} (a b : Fin n) : swap2 a b a = b := by simp [swap2]

private lemma swap2_ne {n : ℕ} (a b x : Fin n) (ha : x ≠ a) (hb : x ≠ b) :
    swap2 a b x = x := by simp [swap2, ha, hb]

private lemma exists_perm_pair {n : ℕ} {a b a' b' : Fin n} (hab : a ≠ b) (ha'b' : a' ≠ b') :
    ∃ σ : Equiv.Perm (Fin n), σ a = a' ∧ σ b = b' := by
  let σ₁ := swap2 a a'
  let σ₂ := swap2 (σ₁ b) b'
  refine ⟨σ₁.trans σ₂, ?_, ?_⟩
  · change σ₂ (σ₁ a) = a'
    have hσ₁a : σ₁ a = a' := swap2_left a a'
    have hne : a' ≠ σ₁ b := fun h => hab (σ₁.injective (hσ₁a.trans h))
    rw [hσ₁a]; exact swap2_ne _ _ _ hne ha'b'
  · exact swap2_left _ b'

private def pairCount {n : ℕ} (i j a b : Fin n) : ℕ :=
  ∑ π : Equiv.Perm (Fin n), if π i = a ∧ π j = b then 1 else 0

private lemma pairCount_const {n : ℕ} {i j a b a' b' : Fin n} (hab : a ≠ b) (ha'b' : a' ≠ b') :
    pairCount i j a b = pairCount i j a' b' := by
  obtain ⟨σ, hσa, hσb⟩ := exists_perm_pair hab ha'b'
  unfold pairCount
  refine Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl (Fin n)) σ) _ _ fun π => ?_
  have heq : (σ (π i) = a' ∧ σ (π j) = b') ↔ (π i = a ∧ π j = b) :=
    ⟨fun ⟨h1, h2⟩ => ⟨σ.injective (h1.trans hσa.symm), σ.injective (h2.trans hσb.symm)⟩,
      fun ⟨h1, h2⟩ => ⟨h1 ▸ hσa, h2 ▸ hσb⟩⟩
  change (if π i = a ∧ π j = b then 1 else 0) = (if σ (π i) = a' ∧ σ (π j) = b' then 1 else 0)
  by_cases hp : π i = a ∧ π j = b
  · rw [ite_eq_left hp, ite_eq_left (heq.mpr hp)]
  · rw [ite_eq_right hp, ite_eq_right fun h => hp (heq.mp h)]

private lemma pairCount_sum_eq_factorial {n : ℕ} (hn2 : 2 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    n * (n - 1) * pairCount i j ⟨0, by omega⟩ ⟨1, by omega⟩ = Nat.factorial n := by
  let c := pairCount i j ⟨0, by omega⟩ ⟨1, by omega⟩
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  have hL : ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, pairCount i j a b = n * (n - 1) * c := by
    calc ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, pairCount i j a b
        = ∑ a : Fin n, ∑ _ ∈ Finset.univ.erase a, c :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb =>
            pairCount_const (Finset.mem_erase.mp hb).1.symm h01
      _ = ∑ _ : Fin n, (n - 1) * c := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = n * (n - 1) * c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  have hR : ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, pairCount i j a b = Nat.factorial n := by
    calc ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, pairCount i j a b
        = ∑ a : Fin n, ∑ π : Equiv.Perm (Fin n),
            ∑ b ∈ Finset.univ.erase a, (if π i = a ∧ π j = b then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ π : Equiv.Perm (Fin n), ∑ a : Fin n,
            ∑ b ∈ Finset.univ.erase a, (if π i = a ∧ π j = b then 1 else 0) := Finset.sum_comm
      _ = ∑ _ : Equiv.Perm (Fin n), 1 := by
          refine Finset.sum_congr rfl fun π _ => ?_
          have hne : π j ∈ Finset.univ.erase (π i) :=
            Finset.mem_erase.mpr ⟨fun h => hij (π.injective h.symm), Finset.mem_univ _⟩
          have hin : ∀ a : Fin n,
              (∑ b ∈ Finset.univ.erase a, if π i = a ∧ π j = b then 1 else 0) =
                if π i = a then 1 else 0 := fun a => by
            by_cases ha : π i = a
            · subst ha; rw [ite_eq_left rfl]
              simp only [true_and]
              rw [Finset.sum_eq_single (π j) (fun b _ hb => ite_eq_right hb.symm) fun h => absurd hne h, ite_eq_left rfl]
            · rw [ite_eq_right ha]; exact Finset.sum_eq_zero fun b _ => ite_eq_right fun h => ha h.1
          simp_rw [hin]
          rw [Finset.sum_eq_single (π i) (fun a _ ha => ite_eq_right ha.symm) fun h => absurd (Finset.mem_univ _) h,
            ite_eq_left rfl]
      _ = Nat.factorial n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul, mul_one]
  exact hL.symm.trans hR

private lemma sum_perm_weight_pair {n : ℕ} (hn2 : 2 ≤ n) (w : Fin n → Fin n → ℕ)
    (i j : Fin n) (hij : i ≠ j) :
    ∑ π : Equiv.Perm (Fin n), w (π i) (π j) =
      pairCount i j ⟨0, by omega⟩ ⟨1, by omega⟩ *
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, w a b := by
  let c := pairCount i j ⟨0, by omega⟩ ⟨1, by omega⟩
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  have hpt : ∀ π : Equiv.Perm (Fin n),
      w (π i) (π j) = ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, if π i = a ∧ π j = b then w a b else 0 :=
    fun π => by
      have hne : π j ∈ Finset.univ.erase (π i) :=
        Finset.mem_erase.mpr ⟨fun h => hij (π.injective h.symm), Finset.mem_univ _⟩
      symm
      rw [Finset.sum_eq_single (π i)]
      · rw [Finset.sum_eq_single (π j) (fun b _ hb => ite_eq_right fun h => hb h.2.symm) fun h => absurd hne h,
          ite_eq_left ⟨rfl, rfl⟩]
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => ite_eq_right fun h => ha h.1.symm
      · intro h; exact absurd (Finset.mem_univ _) h
  calc ∑ π : Equiv.Perm (Fin n), w (π i) (π j)
      = ∑ π : Equiv.Perm (Fin n), ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
          (if π i = a ∧ π j = b then w a b else 0) := Finset.sum_congr rfl fun π _ => hpt π
    _ = ∑ a : Fin n, ∑ π : Equiv.Perm (Fin n), ∑ b ∈ Finset.univ.erase a,
          (if π i = a ∧ π j = b then w a b else 0) := Finset.sum_comm
    _ = ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, ∑ π : Equiv.Perm (Fin n),
          (if π i = a ∧ π j = b then w a b else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, w a b * pairCount i j a b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        unfold pairCount; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun π _ => by
          by_cases h : π i = a ∧ π j = b
          · simp [h]
          · simp [h]
    _ = ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, w a b * c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb =>
          congrArg (w a b * ·) (pairCount_const (Finset.mem_erase.mp hb).1.symm h01)
    _ = c * ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, w a b := by
        simp_rw [← Finset.sum_mul]; exact Nat.mul_comm _ c

/-- Lemma 7.1 (Hamiltonian Cycle Weight Averaging):
`(n - 1) * ∑ π, hamWt hn w π = n! * ∑ a, ∑ b ∈ erase a, w a b`. -/
theorem weighted_cycle_ham_avg {n : ℕ} (hn2 : 2 ≤ n) (hn : 0 < n) (w : Fin n → Fin n → ℕ) :
    (n - 1) * ∑ π : Equiv.Perm (Fin n), hamWt hn w π =
      Nat.factorial n * ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, w a b := by
  let S := ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, w a b
  have hsum : ∑ π : Equiv.Perm (Fin n), hamWt hn w π =
      ∑ i : Fin n, pairCount i (succMod n hn i) ⟨0, by omega⟩ ⟨1, by omega⟩ * S := by
    unfold hamWt; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact sum_perm_weight_pair hn2 w i (succMod n hn i) (succMod_ne hn2 i).symm
  rw [hsum, Finset.mul_sum]
  have hf : ∀ i : Fin n,
      (n - 1) * (pairCount i (succMod n hn i) ⟨0, by omega⟩ ⟨1, by omega⟩ * S) =
        (n - 1) * pairCount i (succMod n hn i) ⟨0, by omega⟩ ⟨1, by omega⟩ * S :=
    fun _ => (Nat.mul_assoc _ _ _).symm
  rw [Finset.sum_congr rfl fun i _ => hf i, ← Finset.sum_mul]
  have hconst : ∀ i : Fin n,
      n * ((n - 1) * pairCount i (succMod n hn i) ⟨0, by omega⟩ ⟨1, by omega⟩) = Nat.factorial n :=
    fun i => by rw [← Nat.mul_assoc]; exact pairCount_sum_eq_factorial hn2 i (succMod n hn i) (succMod_ne hn2 i).symm
  have hmul : ∑ i : Fin n, (n - 1) * pairCount i (succMod n hn i) ⟨0, by omega⟩ ⟨1, by omega⟩ =
      ∑ i : Fin n, Nat.factorial n / n := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := hconst i
    exact Nat.eq_div_of_mul_eq_right (by omega) hi
  rw [hmul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hdvd : n ∣ Nat.factorial n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.factorial_succ]; exact dvd_mul_right _ _
  rw [Nat.mul_div_cancel' hdvd]

/-- Pigeonhole corollary of Lemma 7.1: if `(n - 1) * T ≤ ∑_{a ≠ b} w a b`, then some
Hamiltonian permutation `π : Equiv.Perm (Fin n)` satisfies `T ≤ hamWt hn w π`. -/
theorem exists_hamWt_ge_of_sum_ge {n : ℕ} (hn2 : 2 ≤ n) (hn : 0 < n) (w : Fin n → Fin n → ℕ)
    (T : ℕ) (hsum : (n - 1) * T ≤ ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, w a b) :
    ∃ π : Equiv.Perm (Fin n), T ≤ hamWt hn w π := by
  have havg := weighted_cycle_ham_avg hn2 hn w
  have hfac : (n - 1) * (Nat.factorial n * T) ≤ (n - 1) * ∑ π : Equiv.Perm (Fin n), hamWt hn w π := by
    calc (n - 1) * (Nat.factorial n * T)
        = Nat.factorial n * ((n - 1) * T) := by rw [Nat.mul_left_comm]
      _ ≤ Nat.factorial n * ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, w a b :=
          Nat.mul_le_mul_left _ hsum
      _ = (n - 1) * ∑ π : Equiv.Perm (Fin n), hamWt hn w π := havg.symm
  have htot : Fintype.card (Equiv.Perm (Fin n)) * T ≤ ∑ π : Equiv.Perm (Fin n), hamWt hn w π := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.le_of_mul_le_mul_left hfac (by omega)
  by_contra hnone
  have hlt : ∀ π : Equiv.Perm (Fin n), hamWt hn w π + 1 ≤ T := fun π =>
    Nat.lt_of_not_le fun h => hnone ⟨π, h⟩
  have hbound : ∑ π : Equiv.Perm (Fin n), hamWt hn w π + Fintype.card (Equiv.Perm (Fin n)) ≤
      Fintype.card (Equiv.Perm (Fin n)) * T := by
    calc ∑ π : Equiv.Perm (Fin n), hamWt hn w π + Fintype.card (Equiv.Perm (Fin n))
        = ∑ π : Equiv.Perm (Fin n), (hamWt hn w π + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ ≤ ∑ _ : Equiv.Perm (Fin n), T := Finset.sum_le_sum fun π _ => hlt π
      _ = Fintype.card (Equiv.Perm (Fin n)) * T := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hpos : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
  omega

/-- Sum of adjacency indicators over distinct ordered pairs equals `2 * |E(H)|`. -/
lemma sum_erase_adj {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, (if H.Adj a b then 1 else 0) = 2 * H.edgeFinset.card := by
  have h1 : ∀ a : Fin n,
      ∑ b ∈ Finset.univ.erase a, (if H.Adj a b then 1 else 0) = H.degree a := fun a => by
    have h0 : ∑ b : Fin n, (if H.Adj a b then 1 else 0) = H.degree a := by
      have hfil : Finset.univ.filter (H.Adj a) = H.neighborFinset a := by
        ext; simp [SimpleGraph.mem_neighborFinset]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hfil, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [← Finset.add_sum_erase Finset.univ (fun b => if H.Adj a b then 1 else 0) (Finset.mem_univ a)] at h0
    simpa [H.loopless.irrefl a] using h0
  rw [Finset.sum_congr rfl fun a _ => h1 a, H.sum_degrees_eq_twice_card_edges]

/-- Sum of `2`-on-edges / `1`-on-non-edges weights over ordered distinct pairs. -/
lemma sum_erase_weight_adj2 {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, (if a = b then 0 else if H.Adj a b then 2 else 1) =
      n * (n - 1) + 2 * H.edgeFinset.card := by
  have hpt : ∀ a : Fin n, ∀ b ∈ Finset.univ.erase a,
      (if a = b then 0 else if H.Adj a b then 2 else 1) =
        1 + (if H.Adj a b then 1 else 0) := fun a b hb => by
    rw [ite_eq_right (Finset.mem_erase.mp hb).1.symm]
    by_cases hadj : H.Adj a b <;> simp [hadj]
  calc ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, (if a = b then 0 else if H.Adj a b then 2 else 1)
      = ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, (1 + if H.Adj a b then 1 else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => hpt a b hb
    _ = (∑ a : Fin n, ∑ _ ∈ Finset.univ.erase a, 1) +
          ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, (if H.Adj a b then 1 else 0) := by
        simp_rw [Finset.sum_add_distrib]
    _ = n * (n - 1) + 2 * H.edgeFinset.card := by
        rw [sum_erase_adj H]; congr 1
        simp [Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin]

/-- Sum of `1`-on-edges / `2`-on-non-edges weights over ordered distinct pairs. -/
lemma sum_erase_weight_adj1 {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, (if a = b then 0 else if H.Adj a b then 1 else 2) =
      2 * (n * (n - 1)) - 2 * H.edgeFinset.card := by
  have h2le : 2 * H.edgeFinset.card ≤ n * (n - 1) := by
    rw [← sum_erase_adj H]
    calc ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, (if H.Adj a b then 1 else 0)
        ≤ ∑ a : Fin n, ∑ _ ∈ Finset.univ.erase a, 1 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by split_ifs <;> omega
      _ = n * (n - 1) := by simp [Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin]
  have hadd : ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, (if a = b then 0 else if H.Adj a b then 1 else 2) +
      ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, (if a = b then 0 else if H.Adj a b then 2 else 1) =
      3 * (n * (n - 1)) := by
    simp_rw [← Finset.sum_add_distrib]
    have hpt : ∀ a : Fin n, ∀ b ∈ Finset.univ.erase a,
        (if a = b then 0 else if H.Adj a b then 1 else 2) +
          (if a = b then 0 else if H.Adj a b then 2 else 1) = 3 := fun a b hb => by
      rw [ite_eq_right (Finset.mem_erase.mp hb).1.symm, ite_eq_right (Finset.mem_erase.mp hb).1.symm]
      by_cases hadj : H.Adj a b <;> simp [hadj]
    calc ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, _
        = ∑ a : Fin n, ∑ _ ∈ Finset.univ.erase a, 3 :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => hpt a b hb
      _ = 3 * (n * (n - 1)) := by
          simp [Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin]
          rw [← Nat.mul_assoc]; exact Nat.mul_comm (n * (n - 1)) 3
  rw [sum_erase_weight_adj2 H] at hadd
  omega

end

end KGen
