import MathProofs.StrongCliqueBound.KGen.CycleInterp_Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# KGen.CycleInterp_Main

Even-weight cycle interpolation (`Theorem 7.2`): any symmetric `{1, 2}`-weighted
complete graph on `n ≥ 3` vertices containing a Hamiltonian cycle of weight `≥ 2 * t` (`3 ≤ t`)
contains a simple cycle of length `L ≤ n` and weight `2 * t`.
-/

namespace KGen

section

lemma hamWt_le_two_mul {n : ℕ} (hn : 0 < n) (w : Fin n → Fin n → ℕ) (hw : ∀ a b, w a b ≤ 2) (π : Equiv.Perm (Fin n)) :
    hamWt hn w π ≤ 2 * n := by
  unfold hamWt; calc ∑ i : Fin n, w (π i) (π (succMod n hn i)) ≤ ∑ _ : Fin n, 2 := Finset.sum_le_sum fun _ _ => hw _ _
    _ = 2 * n := by simp [Nat.mul_comm]

lemma exists_max_hamWt {n : ℕ} (hn : 0 < n) (w : Fin n → Fin n → ℕ) (hw : ∀ a b, w a b ≤ 2) :
    ∃ π : Equiv.Perm (Fin n), ∀ π' : Equiv.Perm (Fin n), hamWt hn w π' ≤ hamWt hn w π := by
  classical
  let idP : Equiv.Perm (Fin n) := Equiv.refl _
  obtain ⟨π, hπ⟩ := Nat.findGreatest_spec (P := fun W => ∃ π : Equiv.Perm (Fin n), hamWt hn w π = W)
    (hamWt_le_two_mul hn w hw idP) ⟨idP, rfl⟩
  exact ⟨π, fun π' => hπ ▸ Nat.le_findGreatest (hamWt_le_two_mul hn w hw π') ⟨π', rfl⟩⟩

lemma exists_odd_edge_of_hamWt_odd {n : ℕ} (hn : 0 < n) (w : Fin n → Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) (hodd : hamWt hn w π % 2 = 1) :
    ∃ i₀ : Fin n, w (π i₀) (π (succMod n hn i₀)) % 2 = 1 := by
  by_contra h
  have hev : ∀ i ∈ (Finset.univ : Finset (Fin n)), w (π i) (π (succMod n hn i)) % 2 = 0 % 2 :=
    fun i _ => by have : ¬ w (π i) (π (succMod n hn i)) % 2 = 1 := fun hx => h ⟨i, hx⟩; omega
  have h0 := sum_mod_two_congr Finset.univ (fun i => w (π i) (π (succMod n hn i))) (fun _ => 0) hev
  simp only [Finset.sum_const_zero, Nat.zero_mod] at h0; change (hamWt hn w π) % 2 = 0 at h0; omega

lemma exists_lt_two_of_hamWt_lt {n : ℕ} (hn : 0 < n) (w : Fin n → Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) (hlt : hamWt hn w π < 2 * n) :
    ∃ i₀ : Fin n, w (π i₀) (π (succMod n hn i₀)) < 2 := by
  by_contra h
  have hs : 2 * n ≤ hamWt hn w π := by
    unfold hamWt; calc 2 * n = ∑ _ : Fin n, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin n, w (π i) (π (succMod n hn i)) := Finset.sum_le_sum fun i _ => Nat.le_of_not_lt fun hx => h ⟨i, hx⟩
  omega

private def vAt {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) (k : ℕ) : Fin n := π ⟨k % n, Nat.mod_lt k hn⟩
private lemma vAt_lt {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    vAt hn π k = π ⟨k, hk⟩ := congrArg π (Fin.ext (Nat.mod_eq_of_lt hk))
private lemma vAt_mod {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) {x y : ℕ}
    (h : x % n = y % n) : vAt hn π x = vAt hn π y := congrArg π (Fin.ext h)
private lemma vAt_shift {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) (i k : ℕ) (hk : k < n) :
    ((shiftPerm n i hn).trans π) ⟨k, hk⟩ = vAt hn π (i + k) :=
  congrArg π (Fin.ext (by dsimp [shiftPerm]; rw [Nat.add_comm]))

private lemma perm_mk_ne {n : ℕ} (π : Equiv.Perm (Fin n)) (a b : ℕ) (ha : a < n) (hb : b < n)
    (hab : a ≠ b) : π ⟨a, ha⟩ ≠ π ⟨b, hb⟩ :=
  fun h => hab (by have hv := congrArg Fin.val (π.injective h); dsimp at hv; exact hv)

private lemma vAt_ne {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) (i d : ℕ)
    (hd0 : 0 < d) (hdn : d < n) : vAt hn π i ≠ vAt hn π (i + d) := by
  intro h; have hv := congrArg Fin.val (π.injective h); dsimp [vAt] at hv
  let r := i % n; have hr : r < n := Nat.mod_lt i hn
  have h1 : (i + d) % n = (r + d) % n := by dsimp [r]; rw [Nat.add_mod, Nat.mod_eq_of_lt hdn]
  change r = (i + d) % n at hv; rw [h1] at hv
  by_cases hlt2 : r + d < n
  · rw [Nat.mod_eq_of_lt hlt2] at hv; omega
  · have hm : (r + d) % n = r + d - n := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm] at hv; omega

private lemma sum_a_eq_hamWt {n : ℕ} (hn : 0 < n) (w : Fin n → Fin n → ℕ) (π : Equiv.Perm (Fin n)) :
    ∑ i ∈ Finset.range n, w (vAt hn π i) (vAt hn π (i + 1)) = hamWt hn w π := by
  rw [← Fin.sum_univ_eq_sum_range]; unfold hamWt
  exact Finset.sum_congr rfl fun t _ =>
    congrArg₂ w (vAt_lt hn π t.isLt) (congrArg π (Fin.ext (by dsimp [vAt, succMod])))

private lemma tau_shift_bd {n s : ℕ} (hn : 0 < n) (hs2 : 2 ≤ s) (hsn : s + 2 ≤ n)
    (w : Fin n → Fin n → ℕ) (hw_sym : ∀ a b, w a b = w b a)
    (hw_pos : ∀ a b, a ≠ b → 1 ≤ w a b) (hw_le2 : ∀ a b, w a b ≤ 2)
    (π : Equiv.Perm (Fin n)) (i : ℕ) :
    hamWt hn w ((tauPerm n s hs2 hsn).trans ((shiftPerm n i hn).trans π)) +
        w (vAt hn π i) (vAt hn π (i + 1)) + w (vAt hn π (i + s)) (vAt hn π (i + s + 1)) =
      hamWt hn w π + w (vAt hn π i) (vAt hn π (i + s)) + w (vAt hn π (i + 1)) (vAt hn π (i + 1 + s)) ∧
    hamWt hn w π - 2 ≤ hamWt hn w ((tauPerm n s hs2 hsn).trans ((shiftPerm n i hn).trans π)) := by
  have h1 := hamWt_tauPerm hs2 hsn w hw_sym ((shiftPerm n i hn).trans π)
  have e3 : vAt hn π (i + (s + 1)) = vAt hn π (i + s + 1) := congrArg (vAt hn π) (by omega)
  have e4 : hamWt (by omega : 0 < n) w ((shiftPerm n i hn).trans π) = hamWt hn w π := hamWt_shiftPerm hn w π i
  rw [e4, vAt_shift hn π i 0 hn, vAt_shift hn π i 1 (by omega),
    vAt_shift hn π i s (by omega), vAt_shift hn π i (s + 1) (by omega), Nat.add_zero, e3] at h1
  have h1' : hamWt hn w ((tauPerm n s hs2 hsn).trans ((shiftPerm n i hn).trans π)) +
      w (vAt hn π i) (vAt hn π (i + 1)) + w (vAt hn π (i + s)) (vAt hn π (i + s + 1)) =
      hamWt hn w π + w (vAt hn π i) (vAt hn π (i + s)) + w (vAt hn π (i + 1)) (vAt hn π (i + 1 + s)) := by
    rw [show vAt hn π (i + 1 + s) = vAt hn π (i + s + 1) from congrArg (vAt hn π) (by omega)]; exact h1
  have hne2 : vAt hn π (i + 1) ≠ vAt hn π (i + s + 1) := by
    rw [show i + s + 1 = (i + 1) + s by omega]; exact vAt_ne hn π (i + 1) s (by omega) (by omega)
  have p1 := hw_pos _ _ (vAt_ne hn π i s (by omega) (by omega))
  have p2 : 1 ≤ w (vAt hn π (i + 1)) (vAt hn π (i + 1 + s)) :=
    (congrArg (vAt hn π) (by omega) : vAt hn π (i + s + 1) = vAt hn π (i + 1 + s)) ▸ hw_pos _ _ hne2
  have q1 := hw_le2 (vAt hn π i) (vAt hn π (i + 1)); have q2 := hw_le2 (vAt hn π (i + s)) (vAt hn π (i + s + 1))
  exact ⟨h1', by omega⟩

private lemma tau_shift_congr {n s : ℕ} (hn : 0 < n) (hs2 : 2 ≤ s) (hsn : s + 2 ≤ n)
    (w : Fin n → Fin n → ℕ) (hw_sym : ∀ a b, w a b = w b a)
    (hw_pos : ∀ a b, a ≠ b → 1 ≤ w a b) (hw_le2 : ∀ a b, w a b ≤ 2)
    (π : Equiv.Perm (Fin n)) (hodd : hamWt hn w π % 2 = 1) (i : ℕ)
    (hσ : hamWt hn w ((tauPerm n s hs2 hsn).trans ((shiftPerm n i hn).trans π)) % 2 = 1) :
    (w (vAt hn π i) (vAt hn π (i + s)) + w (vAt hn π (i + 1)) (vAt hn π (i + 1 + s))) % 2 =
      (w (vAt hn π i) (vAt hn π (i + 1)) + w (vAt hn π (i + s)) (vAt hn π (i + s + 1))) % 2 := by
  have h1 := (tau_shift_bd hn hs2 hsn w hw_sym hw_pos hw_le2 π i).1; omega

private lemma parity_drop_even {m : ℕ} (hm : 2 ≤ m) (hn : 0 < 2 * m)
    (w : Fin (2 * m) → Fin (2 * m) → ℕ) (hw_sym : ∀ a b, w a b = w b a)
    (hw_pos : ∀ a b, a ≠ b → 1 ≤ w a b) (hw_le2 : ∀ a b, w a b ≤ 2)
    (π : Equiv.Perm (Fin (2 * m)))
    (hmax : ∀ π' : Equiv.Perm (Fin (2 * m)), hamWt hn w π' ≤ hamWt hn w π)
    (hodd : hamWt hn w π % 2 = 1) :
    ∃ π' : Equiv.Perm (Fin (2 * m)), hamWt hn w π' = hamWt hn w π - 1 := by
  by_cases hev : ∃ i ∈ Finset.range m,
      hamWt hn w ((tauPerm (2 * m) m hm (by omega)).trans ((shiftPerm (2 * m) i hn).trans π)) % 2 = 0
  · obtain ⟨i, _, hi⟩ := hev
    have hge := (tau_shift_bd hn hm (by omega : m + 2 ≤ 2 * m) w hw_sym hw_pos hw_le2 π i).2
    have hle := hmax ((tauPerm (2 * m) m hm (by omega)).trans ((shiftPerm (2 * m) i hn).trans π))
    exact ⟨(tauPerm (2 * m) m hm (by omega)).trans ((shiftPerm (2 * m) i hn).trans π), by omega⟩
  · exfalso
    let g : ℕ → ℕ := fun i => w (vAt hn π i) (vAt hn π (i + m))
    let a : ℕ → ℕ := fun i => w (vAt hn π i) (vAt hn π (i + 1))
    have hcongr : ∀ i ∈ Finset.range m, (g i + g (i + 1)) % 2 = (a i + a (i + m)) % 2 := fun i hi =>
      tau_shift_congr hn hm (by omega) w hw_sym hw_pos hw_le2 π hodd i <| by
        have hne : ¬ hamWt hn w ((tauPerm (2 * m) m hm (by omega)).trans ((shiftPerm (2 * m) i hn).trans π)) % 2 = 0 :=
          fun h0 => hev ⟨i, hi, h0⟩
        omega
    have hsum := (sum_range_add_succ_mod_two g m).symm.trans (sum_mod_two_congr (Finset.range m) _ _ hcongr)
    have hgm : g m = g 0 := by
      have hm0 : vAt hn π (m + m) = vAt hn π 0 := vAt_mod hn π (by rw [show m + m = 2 * m by omega, Nat.mod_self, Nat.zero_mod])
      change w (vAt hn π m) (vAt hn π (m + m)) = w (vAt hn π 0) (vAt hn π (0 + m)); rw [hm0, Nat.zero_add, hw_sym]
    have ha_sum : ∑ i ∈ Finset.range m, (a i + a (i + m)) = hamWt hn w π := by
      rw [Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => by rw [Nat.add_comm i m] : ∀ i ∈ Finset.range m, a (i + m) = a (m + i)),
        ← Finset.sum_range_add a m m, show m + m = 2 * m by omega, sum_a_eq_hamWt]
    rw [hgm, ha_sum] at hsum; omega

private lemma parity_drop_odd {m : ℕ} (hm : 2 ≤ m) (hn : 0 < 2 * m + 1)
    (w : Fin (2 * m + 1) → Fin (2 * m + 1) → ℕ) (hw_sym : ∀ a b, w a b = w b a)
    (hw_pos : ∀ a b, a ≠ b → 1 ≤ w a b) (hw_le2 : ∀ a b, w a b ≤ 2)
    (π : Equiv.Perm (Fin (2 * m + 1))) (hmax : ∀ π', hamWt hn w π' ≤ hamWt hn w π)
    (hodd : hamWt hn w π % 2 = 1) :
    ∃ (L : ℕ) (c : SimpleCycle (2 * m + 1) L), L ≤ 2 * m + 1 ∧ cycWt w c = hamWt hn w π - 1 := by
  obtain ⟨i₀, hi₀⟩ := exists_odd_edge_of_hamWt_odd hn w π hodd
  let π₀ : Equiv.Perm (Fin (2 * m + 1)) := (shiftPerm (2 * m + 1) i₀.1 hn).trans π
  have hW0 : hamWt hn w π₀ = hamWt hn w π := hamWt_shiftPerm hn w π i₀.1
  have hw01 : w (π₀ ⟨0, hn⟩) (π₀ ⟨1, by omega⟩) = 1 := by
    have e0 : π₀ ⟨0, hn⟩ = π i₀ := congrArg π (Fin.ext (by dsimp [π₀, shiftPerm]; simp [Nat.mod_eq_of_lt i₀.isLt]))
    have e1 : π₀ ⟨1, by omega⟩ = π (succMod (2 * m + 1) hn i₀) :=
      congrArg π (Fin.ext (by dsimp [π₀, shiftPerm, succMod]; rw [Nat.add_comm 1 i₀.1]))
    rw [e0, e1]; have := hw_le2 (π i₀) (π (succMod (2 * m + 1) hn i₀)); omega
  let sc := shortcutZero (by omega : 4 ≤ 2 * m + 1) π₀
  have hsc_wt : cycWt w sc + w (π₀ ⟨2 * m, by omega⟩) (π₀ ⟨0, hn⟩) + 1 =
      hamWt hn w π + w (π₀ ⟨2 * m, by omega⟩) (π₀ ⟨1, by omega⟩) := by
    have h0 := shortcutZero_wt (by omega : 4 ≤ 2 * m + 1) w π₀
    rw [(Fin.ext (by dsimp) : (⟨2 * m + 1 - 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩), hW0, hw01] at h0; exact h0
  have hne2m1 : π₀ ⟨2 * m, by omega⟩ ≠ π₀ ⟨1, by omega⟩ := fun h => by have hv := congrArg Fin.val (π₀.injective h); dsimp at hv; omega
  have hsc_bd : hamWt hn w π - 2 ≤ cycWt w sc ∧ cycWt w sc ≤ hamWt hn w π := by
    have p1 := hw_pos _ _ hne2m1; have q1 := hw_le2 (π₀ ⟨2 * m, by omega⟩) (π₀ ⟨0, hn⟩)
    have q2 := hw_le2 (π₀ ⟨2 * m, by omega⟩) (π₀ ⟨1, by omega⟩)
    have p2 := hw_pos (π₀ ⟨2 * m, by omega⟩) (π₀ ⟨0, hn⟩) fun h => by have hv := congrArg Fin.val (π₀.injective h); dsimp at hv; omega
    exact ⟨by omega, by omega⟩
  by_cases hsc_ev : cycWt w sc % 2 = 0
  · exact ⟨2 * m, sc, by omega, by omega⟩
  · by_cases hτ_ev : ∃ i ∈ Finset.range (m + 1),
        hamWt hn w ((tauPerm (2 * m + 1) m hm (by omega)).trans ((shiftPerm (2 * m + 1) i hn).trans π₀)) % 2 = 0
    · obtain ⟨i, _, hi⟩ := hτ_ev
      have hge := (tau_shift_bd hn hm (by omega : m + 2 ≤ 2 * m + 1) w hw_sym hw_pos hw_le2 π₀ i).2
      rw [hW0] at hge; have hle := hmax ((tauPerm (2 * m + 1) m hm (by omega)).trans ((shiftPerm (2 * m + 1) i hn).trans π₀))
      refine ⟨2 * m + 1, hamCycle (by omega) ((tauPerm (2 * m + 1) m hm (by omega)).trans ((shiftPerm (2 * m + 1) i hn).trans π₀)),
        le_refl _, ?_⟩
      rw [cycWt_hamCycle]; change hamWt hn w ((tauPerm (2 * m + 1) m hm (by omega)).trans ((shiftPerm (2 * m + 1) i hn).trans π₀)) = hamWt hn w π - 1; omega
    · let g : ℕ → ℕ := fun i => w (vAt hn π₀ i) (vAt hn π₀ (i + m))
      let a : ℕ → ℕ := fun i => w (vAt hn π₀ i) (vAt hn π₀ (i + 1))
      have hcongr : ∀ i ∈ Finset.range (m + 1), (g i + g (i + 1)) % 2 = (a i + a (i + m)) % 2 := fun i hi =>
        tau_shift_congr hn hm (by omega) w hw_sym hw_pos hw_le2 π₀ (by rw [hW0]; exact hodd) i <| by
          have hne : ¬ hamWt hn w ((tauPerm (2 * m + 1) m hm (by omega)).trans ((shiftPerm (2 * m + 1) i hn).trans π₀)) % 2 = 0 :=
            fun h0 => hτ_ev ⟨i, hi, h0⟩
          omega
      have hsum := (sum_range_add_succ_mod_two g (m + 1)).symm.trans (sum_mod_two_congr (Finset.range (m + 1)) _ _ hcongr)
      have ha_sum : ∑ i ∈ Finset.range (m + 1), (a i + a (i + m)) = hamWt hn w π + a m := by
        rw [Finset.sum_add_distrib, Finset.sum_range_succ a m,
          Finset.sum_congr rfl (fun i _ => by rw [Nat.add_comm i m] : ∀ i ∈ Finset.range (m + 1), a (i + m) = a (m + i)),
          add_assoc, add_comm (a m), ← add_assoc, ← Finset.sum_range_add a m (m + 1),
          show m + (m + 1) = 2 * m + 1 by omega, sum_a_eq_hamWt, hW0]
      have hg0 : g 0 = w (π₀ ⟨m, by omega⟩) (π₀ ⟨0, hn⟩) := by
        have e0 := vAt_lt hn π₀ hn; have em := (congrArg (vAt hn π₀) (Nat.zero_add m)).trans (vAt_lt hn π₀ (by omega : m < 2 * m + 1))
        change w (vAt hn π₀ 0) (vAt hn π₀ (0 + m)) = _; rw [e0, em, hw_sym]
      have hg1 : g (m + 1) = w (π₀ ⟨0, hn⟩) (π₀ ⟨m + 1, by omega⟩) := by
        have e1 := vAt_lt hn π₀ (by omega : m + 1 < 2 * m + 1)
        have e2 : vAt hn π₀ (m + 1 + m) = π₀ ⟨0, hn⟩ :=
          (vAt_mod hn π₀ (by rw [show m + 1 + m = 2 * m + 1 by omega, Nat.mod_self, Nat.zero_mod])).trans (vAt_lt hn π₀ hn)
        change w (vAt hn π₀ (m + 1)) (vAt hn π₀ (m + 1 + m)) = _; rw [e1, e2, hw_sym]
      have ham_eq : a m = w (π₀ ⟨m, by omega⟩) (π₀ ⟨m + 1, by omega⟩) :=
        congrArg₂ w (vAt_lt hn π₀ (by omega : m < 2 * m + 1)) (vAt_lt hn π₀ (by omega : m + 1 < 2 * m + 1))
      rw [ha_sum, hg0, hg1, ham_eq] at hsum
      have hrho : hamWt hn w ((rhoPerm m hm).trans π₀) + w (π₀ ⟨2 * m, by omega⟩) (π₀ ⟨0, hn⟩) + 1 + w (π₀ ⟨m, by omega⟩) (π₀ ⟨m + 1, by omega⟩) =
          hamWt hn w π + w (π₀ ⟨2 * m, by omega⟩) (π₀ ⟨1, by omega⟩) + w (π₀ ⟨m, by omega⟩) (π₀ ⟨0, hn⟩) + w (π₀ ⟨0, hn⟩) (π₀ ⟨m + 1, by omega⟩) := by
        have h0 := hamWt_rhoPerm hm w π₀; rw [hW0, hw01] at h0; exact h0
      have p1 := hw_pos _ _ hne2m1; have q1 := hw_le2 (π₀ ⟨2 * m, by omega⟩) (π₀ ⟨0, hn⟩); have q2 := hw_le2 (π₀ ⟨m, by omega⟩) (π₀ ⟨m + 1, by omega⟩)
      have p2 := hw_pos (π₀ ⟨m, by omega⟩) (π₀ ⟨0, hn⟩) fun h => by have hv := congrArg Fin.val (π₀.injective h); dsimp at hv; omega
      have p3 := hw_pos (π₀ ⟨0, hn⟩) (π₀ ⟨m + 1, by omega⟩) fun h => by have hv := congrArg Fin.val (π₀.injective h); dsimp at hv; omega
      have hle := hmax ((rhoPerm m hm).trans π₀)
      exact ⟨2 * m + 1, hamCycle (by omega) ((rhoPerm m hm).trans π₀), le_refl _, by rw [cycWt_hamCycle]; omega⟩

private lemma parity_drop_any {n : ℕ} (hn4 : 4 ≤ n) (hn : 0 < n) (w : Fin n → Fin n → ℕ)
    (hw_sym : ∀ a b, w a b = w b a) (hw_pos : ∀ a b, a ≠ b → 1 ≤ w a b)
    (hw_le2 : ∀ a b, w a b ≤ 2) (π : Equiv.Perm (Fin n))
    (hmax : ∀ π' : Equiv.Perm (Fin n), hamWt hn w π' ≤ hamWt hn w π)
    (hodd : hamWt hn w π % 2 = 1) :
    ∃ (L : ℕ) (c : SimpleCycle n L), L ≤ n ∧ cycWt w c = hamWt hn w π - 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hqn : n = 2 * (n / 2) := by omega
    generalize n / 2 = q at hqn; subst hqn
    obtain ⟨π', hπ'⟩ := parity_drop_even (by omega : 2 ≤ q) hn w hw_sym hw_pos hw_le2 π hmax hodd
    exact ⟨2 * q, hamCycle (by omega) π', le_refl _, by rw [cycWt_hamCycle]; exact hπ'⟩
  · have hqn : n = 2 * (n / 2) + 1 := by omega
    generalize n / 2 = q at hqn; subst hqn
    exact parity_drop_odd (by omega : 2 ≤ q) hn w hw_sym hw_pos hw_le2 π hmax hodd

private def predAt {m : ℕ} (_hm : 0 < m) (p y : Fin (m + 1)) : Fin m :=
  if _ : y.1 < p.1 then ⟨y.1, by omega⟩ else ⟨y.1 - 1, by omega⟩

private lemma succAbove_predAt {m : ℕ} (hm : 0 < m) (p y : Fin (m + 1)) (hy : y ≠ p) :
    p.succAbove (predAt hm p y) = y := by
  by_cases h : y.1 < p.1
  · unfold predAt; rw [dite_eq_left h, Fin.succAbove_of_castSucc_lt _ _ (show Fin.castSucc ⟨y.1, by omega⟩ < p from h)]; rfl
  · have hlt : p.1 < y.1 := lt_of_le_of_ne (Nat.le_of_not_lt h) fun he => hy (Fin.ext he.symm)
    unfold predAt; rw [dite_eq_right h, Fin.succAbove_of_le_castSucc _ _ (Nat.le_sub_one_of_lt hlt)]
    exact Fin.ext (by dsimp; omega)

private lemma predAt_succAbove {m : ℕ} (hm : 0 < m) (p : Fin (m + 1)) (j : Fin m) :
    predAt hm p (p.succAbove j) = j := by
  rcases p.castSucc_lt_or_lt_succ j with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]; apply Fin.ext; unfold predAt
    rw [dite_eq_left (show (Fin.castSucc j).1 < p.1 from h)]; rfl
  · rw [Fin.succAbove_of_lt_succ _ _ h]; apply Fin.ext; unfold predAt
    have hnot : ¬ (j.succ).1 < p.1 := by have : p.1 < j.1 + 1 := h; omega
    rw [dite_eq_right hnot]; exact Nat.add_sub_cancel j.1 1

private def shortcutPerm {m : ℕ} (hm : 3 ≤ m) (π : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin m) where
  toFun j := predAt (by omega) (π 0) (π ⟨j.1 + 1, by omega⟩)
  invFun j := ⟨(π.symm ((π 0).succAbove j)).1 - 1, by have hlt := (π.symm ((π 0).succAbove j)).isLt; omega⟩
  left_inv j := by
    have hne : π ⟨j.1 + 1, by omega⟩ ≠ π 0 := fun h => by have hv := congrArg Fin.val (π.injective h); dsimp at hv; omega
    apply Fin.ext; dsimp; rw [succAbove_predAt (by omega) _ _ hne, Equiv.symm_apply_apply]; rfl
  right_inv j := by
    have hs : (π.symm ((π 0).succAbove j)).1 ≠ 0 := fun h => Fin.succAbove_ne (π 0) j <|
      by have := congrArg π (Fin.ext h : π.symm ((π 0).succAbove j) = 0); rwa [Equiv.apply_symm_apply] at this
    have hlt := (π.symm ((π 0).succAbove j)).isLt
    have hex : (⟨(π.symm ((π 0).succAbove j)).1 - 1 + 1, by omega⟩ : Fin (m + 1)) =
        π.symm ((π 0).succAbove j) := Fin.ext (by dsimp; omega)
    dsimp; rw [hex, Equiv.apply_symm_apply, predAt_succAbove]

private lemma succAbove_shortcutPerm {m : ℕ} (hm : 3 ≤ m) (π : Equiv.Perm (Fin (m + 1))) (j : Fin m) :
    (π 0).succAbove (shortcutPerm hm π j) = π ⟨j.1 + 1, by omega⟩ :=
  succAbove_predAt (by omega) (π 0) _ fun h => by have hv := congrArg Fin.val (π.injective h); dsimp at hv; omega
private lemma hamWt_shortcutPerm {m : ℕ} (hm : 3 ≤ m) (w : Fin (m + 1) → Fin (m + 1) → ℕ) (π : Equiv.Perm (Fin (m + 1))) :
    hamWt (by omega) (fun a b => w ((π 0).succAbove a) ((π 0).succAbove b)) (shortcutPerm hm π) =
      cycWt w (shortcutZero (by omega : 4 ≤ m + 1) π) := by
  unfold hamWt cycWt; refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [shortcutZero]; rw [succAbove_shortcutPerm hm π j, succAbove_shortcutPerm hm π (succMod m (by omega) j)]
private def liftCycle {m L : ℕ} (p : Fin (m + 1)) (c : SimpleCycle m L) : SimpleCycle (m + 1) L where
  hL := c.hL; f i := p.succAbove (c.f i); hinj := Fin.succAbove_right_injective.comp c.hinj
private lemma cycWt_liftCycle {m L : ℕ} (w : Fin (m + 1) → Fin (m + 1) → ℕ) (p : Fin (m + 1)) (c : SimpleCycle m L) :
    cycWt w (liftCycle p c) = cycWt (fun a b => w (p.succAbove a) (p.succAbove b)) c := rfl

private lemma rot_shortcut_step {n t : ℕ} (hn4 : 4 ≤ n) (hn : 0 < n) (w : Fin n → Fin n → ℕ)
    (hw_sym : ∀ a b, w a b = w b a) (π : Equiv.Perm (Fin n)) (hW : hamWt hn w π = 2 * n)
    (hw_pos : ∀ a b, a ≠ b → 1 ≤ w a b) (hw2 : ∀ a b, w a b ≤ 2) (h3 : 2 * n = 2 * t + 2) :
    ∃ (L : ℕ) (c : SimpleCycle n L), L ≤ n ∧ cycWt w c = 2 * t := by
  have hedge : ∀ k (hk : k + 1 < n), w (π ⟨k, by omega⟩) (π ⟨k + 1, hk⟩) = 2 := fun k hk => by
    by_contra hne
    have hsuc : succMod n hn ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := succMod_of_lt hn (by dsimp; omega)
    have hlt : w (π ⟨k, by omega⟩) (π (succMod n hn ⟨k, by omega⟩)) ≤ 1 := by
      rw [hsuc]; have := hw2 (π ⟨k, by omega⟩) (π ⟨k + 1, hk⟩); omega
    have hltW : hamWt hn w π < 2 * n := by
      unfold hamWt
      calc ∑ j : Fin n, w (π j) (π (succMod n hn j))
          = w (π ⟨k, by omega⟩) (π (succMod n hn ⟨k, by omega⟩)) +
              ∑ j ∈ Finset.univ.erase ⟨k, by omega⟩, w (π j) (π (succMod n hn j)) :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
        _ ≤ 1 + ∑ _ ∈ Finset.univ.erase (⟨k, by omega⟩ : Fin n), 2 :=
            Nat.add_le_add hlt (Finset.sum_le_sum fun _ _ => hw2 _ _)
        _ = 1 + 2 * (n - 1) := by simp [Finset.card_erase_of_mem, Nat.mul_comm]
        _ < 2 * n := by omega
    omega
  have h01 := hedge 0 (by omega); have h12 := hedge 1 (by omega); have h23 := hedge 2 (by omega)
  by_cases hc02 : w (π ⟨0, hn⟩) (π ⟨2, by omega⟩) = 2
  · by_cases hn4' : n = 4
    · refine ⟨3, ⟨le_refl 3, fun i => π ⟨i.1, by omega⟩, fun a b h => by
        have hv := congrArg Fin.val (π.injective h); ext; dsimp at hv; omega⟩, by omega, ?_⟩
      unfold cycWt; rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} from by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; dsimp only
      change w (π ⟨0, hn⟩) (π ⟨1, by omega⟩) + (w (π ⟨1, by omega⟩) (π ⟨2, by omega⟩) + w (π ⟨2, by omega⟩) (π ⟨0, hn⟩)) = 2 * t
      rw [hw_sym (π ⟨2, by omega⟩) (π ⟨0, hn⟩), h01, h12, hc02]; omega
    · let π1 := (shiftPerm n 1 hn).trans π
      refine ⟨n - 1, shortcutZero hn4 π1, by omega, ?_⟩
      have hsc := shortcutZero_wt hn4 w π1
      have e_l : π1 ⟨n - 1, by omega⟩ = π ⟨0, hn⟩ := (vAt_shift hn π 1 (n - 1) (by omega)).trans <|
        (vAt_mod hn π (by rw [show 1 + (n - 1) = n by omega, Nat.mod_self, Nat.zero_mod])).trans (vAt_lt hn π hn)
      have e_0 : π1 ⟨0, by omega⟩ = π ⟨1, by omega⟩ :=
        (vAt_shift hn π 1 0 hn).trans <| (congrArg (vAt hn π) (Nat.add_zero 1)).trans (vAt_lt hn π (by omega))
      have e_1 : π1 ⟨1, by omega⟩ = π ⟨2, by omega⟩ := (vAt_shift hn π 1 1 (by omega)).trans (vAt_lt hn π (by omega))
      rw [show hamWt (by omega) w π1 = hamWt hn w π from hamWt_shiftPerm hn w π 1, hW, e_l, e_0, e_1, h01, h12, hc02] at hsc; omega
  · by_cases hc13 : w (π ⟨1, by omega⟩) (π ⟨3, by omega⟩) = 2
    · let π2 := (shiftPerm n 2 hn).trans π
      refine ⟨n - 1, shortcutZero hn4 π2, by omega, ?_⟩
      have hsc := shortcutZero_wt hn4 w π2
      have e_l : π2 ⟨n - 1, by omega⟩ = π ⟨1, by omega⟩ := (vAt_shift hn π 2 (n - 1) (by omega)).trans <|
        (vAt_mod hn π (by rw [show 2 + (n - 1) = n + 1 by omega, Nat.add_mod_left])).trans (vAt_lt hn π (by omega))
      have e_0 : π2 ⟨0, by omega⟩ = π ⟨2, by omega⟩ :=
        (vAt_shift hn π 2 0 hn).trans <| (congrArg (vAt hn π) (Nat.add_zero 2)).trans (vAt_lt hn π (by omega))
      have e_1 : π2 ⟨1, by omega⟩ = π ⟨3, by omega⟩ := (vAt_shift hn π 2 1 (by omega)).trans (vAt_lt hn π (by omega))
      rw [show hamWt (by omega) w π2 = hamWt hn w π from hamWt_shiftPerm hn w π 2, hW, e_l, e_0, e_1, h12, h23, hc13] at hsc; omega
    · have hc02' : w (π ⟨0, hn⟩) (π ⟨2, by omega⟩) = 1 := by
        have := hw_pos _ _ (perm_mk_ne π 0 2 hn (by omega) (by omega))
        have := hw2 (π ⟨0, hn⟩) (π ⟨2, by omega⟩); omega
      have hc13' : w (π ⟨1, by omega⟩) (π ⟨3, by omega⟩) = 1 := by
        have := hw_pos _ _ (perm_mk_ne π 1 3 (by omega) (by omega) (by omega))
        have := hw2 (π ⟨1, by omega⟩) (π ⟨3, by omega⟩); omega
      refine ⟨n, hamCycle (by omega) ((tauPerm n 2 (le_refl 2) hn4).trans π), le_refl n, ?_⟩
      have htau := hamWt_tauPerm (le_refl 2) hn4 w hw_sym π
      have h_eq0 : hamWt hn w π = hamWt (by omega) w π := rfl
      change hamWt (by omega) w _ + w (π ⟨0, hn⟩) (π ⟨1, by omega⟩) + w (π ⟨2, by omega⟩) (π ⟨3, by omega⟩) =
        hamWt (by omega) w π + w (π ⟨0, hn⟩) (π ⟨2, by omega⟩) + w (π ⟨1, by omega⟩) (π ⟨3, by omega⟩) at htau
      rw [← h_eq0, hW, h01, h23, hc02', hc13'] at htau; rw [cycWt_hamCycle]; omega

/-- Theorem 7.2 (Even-Weight Cycle Interpolation): any symmetric `{1, 2}`-weighted complete
graph on `n ≥ 3` vertices containing a Hamiltonian cycle of weight `≥ 2 * t` (`3 ≤ t`)
contains a simple cycle of length `L ≤ n` and weight exactly `2 * t`. -/
theorem even_weight_cycle_interpolation :
    ∀ {n t : ℕ} (hn : 3 ≤ n) (_ht : 3 ≤ t) (w : Fin n → Fin n → ℕ),
      (∀ a b, w a b = w b a) → (∀ a b, a ≠ b → 1 ≤ w a b) → (∀ a b, w a b ≤ 2) →
      (∃ π₀ : Equiv.Perm (Fin n), 2 * t ≤ hamWt (Nat.lt_of_lt_of_le (by decide) hn) w π₀) →
      ∃ (L : ℕ) (c : SimpleCycle n L), L ≤ n ∧ cycWt w c = 2 * t
  | 0, _, hn, _, _, _, _, _, _ | 1, _, hn, _, _, _, _, _, _ | 2, _, hn, _, _, _, _, _, _ => by omega
  | 3, t, hn, _ht, w, _, _, hw2, ⟨π₀, hπ₀⟩ =>
    ⟨3, hamCycle hn π₀, le_refl 3, by
      rw [cycWt_hamCycle]
      exact le_antisymm (le_trans (hamWt_le_two_mul _ w hw2 π₀) (show 2 * 3 ≤ 2 * t by omega)) hπ₀⟩
  | m + 4, t, hn, ht, w, hw_sym, hw_pos, hw2, ⟨π₀, hπ₀⟩ => by
    have hn4 : 4 ≤ m + 4 := by omega
    have hn0 : 0 < m + 4 := by omega
    obtain ⟨π, hmax⟩ := exists_max_hamWt hn0 w hw2
    have hW_ge : 2 * t ≤ hamWt hn0 w π := le_trans hπ₀ (hmax π₀)
    by_cases hweq : hamWt hn0 w π = 2 * t
    · exact ⟨m + 4, hamCycle (by omega) π, le_refl _, by rw [cycWt_hamCycle]; exact hweq⟩
    · by_cases hw1 : hamWt hn0 w π = 2 * t + 1
      · obtain ⟨L, c, hL, hc⟩ := parity_drop_any hn4 hn0 w hw_sym hw_pos hw2 π hmax (by omega)
        exact ⟨L, c, hL, by omega⟩
      · by_cases hfull : hamWt hn0 w π = 2 * t + 2 ∧ hamWt hn0 w π = 2 * (m + 4)
        · exact rot_shortcut_step hn4 hn0 w hw_sym π hfull.2 hw_pos hw2 (by omega)
        · have hm3 : 3 ≤ m + 3 := by omega
          have step : ∀ π₁ : Equiv.Perm (Fin (m + 4)), hamWt hn0 w π₁ = hamWt hn0 w π →
              (hamWt hn0 w π = 2 * t + 2 → w (π₁ ⟨0, hn0⟩) (π₁ ⟨1, by omega⟩) ≤ 1) →
              ∃ (L : ℕ) (c : SimpleCycle (m + 4) L), L ≤ m + 4 ∧ cycWt w c = 2 * t := by
            intro π₁ hW1 hw01; let p := π₁ 0
            let w_sub : Fin (m + 3) → Fin (m + 3) → ℕ := fun a b => w (p.succAbove a) (p.succAbove b)
            have hsc_bd : 2 * t ≤ hamWt (Nat.lt_of_lt_of_le (by decide) hm3) w_sub (shortcutPerm hm3 π₁) := by
              change 2 * t ≤ hamWt (by omega) w_sub (shortcutPerm hm3 π₁); rw [hamWt_shortcutPerm]
              let fm3 : Fin (m + 4) := ⟨m + 3, by omega⟩
              let f0 : Fin (m + 4) := ⟨0, hn0⟩; let f1 : Fin (m + 4) := ⟨1, by omega⟩
              have hsc : cycWt w (shortcutZero hn4 π₁) + w (π₁ fm3) (π₁ f0) + w (π₁ f0) (π₁ f1) =
                  hamWt hn0 w π + w (π₁ fm3) (π₁ f1) := by
                have h0 := shortcutZero_wt hn4 w π₁; rw [← hW1]; exact h0
              have p1 : 1 ≤ w (π₁ fm3) (π₁ f1) := hw_pos _ _ (perm_mk_ne π₁ (m + 3) 1 (by omega) (by omega) (by omega))
              have p2 := hw2 (π₁ fm3) (π₁ f0); have p3 := hw2 (π₁ f0) (π₁ f1)
              have p4 : hamWt hn0 w π = 2 * t + 2 → w (π₁ f0) (π₁ f1) ≤ 1 := hw01
              by_cases hw2_eq : hamWt hn0 w π = 2 * t + 2
              · have := p4 hw2_eq; omega
              · omega
            obtain ⟨L, c_sub, hL, hc_sub⟩ := even_weight_cycle_interpolation hm3 ht w_sub
              (fun a b => hw_sym _ _) (fun a b h => hw_pos _ _ fun he => h (Fin.succAbove_right_injective he))
              (fun a b => hw2 _ _) ⟨shortcutPerm hm3 π₁, hsc_bd⟩
            exact ⟨L, liftCycle p c_sub, by omega, by rw [cycWt_liftCycle]; exact hc_sub⟩
          by_cases hw2_eq : hamWt hn0 w π = 2 * t + 2
          · have hlt : hamWt hn0 w π < 2 * (m + 4) :=
              lt_of_le_of_ne (hamWt_le_two_mul hn0 w hw2 π) fun he => hfull ⟨hw2_eq, he⟩
            obtain ⟨i₀, hi₀⟩ := exists_lt_two_of_hamWt_lt hn0 w π hlt
            let π₁ := (shiftPerm (m + 4) i₀.1 hn0).trans π
            refine step π₁ (hamWt_shiftPerm hn0 w π i₀.1) fun _ => ?_
            have e0 : π₁ ⟨0, hn0⟩ = π i₀ := congrArg π (Fin.ext (by dsimp [π₁, shiftPerm]; simp [Nat.mod_eq_of_lt i₀.isLt]))
            have e1 : π₁ ⟨1, by omega⟩ = π (succMod (m + 4) hn0 i₀) :=
              congrArg π (Fin.ext (by dsimp [π₁, shiftPerm, succMod]; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 4), Nat.add_comm]))
            rw [e0, e1]; omega
          · exact step π rfl fun h => absurd h hw2_eq
end
end KGen
