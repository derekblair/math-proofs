import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# KGen.CycleInterp_Perm

Self-contained cyclic permutation, weight, 2-opt involution (`tauPerm`), relocation
bijection (`rhoPerm`), shortcutting (`shortcutZero`), and mod-2 telescoping primitives
on `Fin n` (Tier 0: zero `SimpleGraph` imports, zero `Mathlib.Tactic.*` imports).
-/

namespace KGen

section

/-- Cyclic successor `(i + 1) % L` on `Fin L`. -/
def succMod (L : ℕ) (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩

lemma succMod_ne {L : ℕ} (hL : 2 ≤ L) (i : Fin L) : succMod L (by omega) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [succMod] at hv
  by_cases hi : i.1 + 1 < L
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · have hi_eq : i.1 + 1 = L := by omega
    rw [hi_eq, Nat.mod_self] at hv; omega

lemma succMod_of_lt {L : ℕ} (hL : 0 < L) {i : Fin L} (hi : i.1 + 1 < L) :
    succMod L hL i = ⟨i.1 + 1, hi⟩ :=
  Fin.ext (Nat.mod_eq_of_lt hi)

lemma succMod_last {L : ℕ} (hL : 0 < L) {i : Fin L} (hi : i.1 = L - 1) :
    succMod L hL i = ⟨0, hL⟩ :=
  Fin.ext (by dsimp [succMod]; rw [hi, show L - 1 + 1 = L by omega, Nat.mod_self])

/-- A simple cycle of length `L ≥ 3` in `K_n`. -/
structure SimpleCycle (n L : ℕ) where
  hL : 3 ≤ L
  f : Fin L → Fin n
  hinj : Function.Injective f

/-- Cyclic weight of a `SimpleCycle n L`. -/
def cycWt {n L : ℕ} (w : Fin n → Fin n → ℕ) (c : SimpleCycle n L) : ℕ :=
  ∑ i : Fin L, w (c.f i) (c.f (succMod L (Nat.lt_of_lt_of_le (by decide) c.hL) i))

/-- Cyclic weight of a Hamiltonian permutation `π : Equiv.Perm (Fin n)`. -/
def hamWt {n : ℕ} (hn : 0 < n) (w : Fin n → Fin n → ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, w (π i) (π (succMod n hn i))

/-- Promote a permutation `π : Equiv.Perm (Fin n)` (`3 ≤ n`) to a `SimpleCycle n n`. -/
def hamCycle {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) : SimpleCycle n n where
  hL := hn; f := π; hinj := π.injective

lemma cycWt_hamCycle {n : ℕ} (hn : 3 ≤ n) (w : Fin n → Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) :
    cycWt w (hamCycle hn π) = hamWt (by omega) w π := rfl

private lemma sum_eq_add2_of_eq_outside {α : Type*} [DecidableEq α] [Fintype α]
    (a b : α) (hab : a ≠ b) (f g : α → ℕ)
    (hrest : ∀ t, t ≠ a → t ≠ b → f t = g t) :
    (∑ t : α, f t) + g a + g b = (∑ t : α, g t) + f a + f b := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ a),
    ← Finset.add_sum_erase _ g (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have hc : ∑ t ∈ (Finset.univ.erase a).erase b, f t =
      ∑ t ∈ (Finset.univ.erase a).erase b, g t :=
    Finset.sum_congr rfl fun t ht =>
      hrest t (Finset.mem_erase.mp (Finset.mem_of_mem_erase ht)).1 (Finset.mem_erase.mp ht).1
  rw [hc]; omega

private lemma sum_eq_add3_of_eq_outside {α : Type*} [DecidableEq α] [Fintype α]
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f g : α → ℕ)
    (hrest : ∀ t, t ≠ a → t ≠ b → t ≠ c → f t = g t) :
    (∑ t : α, f t) + g a + g b + g c = (∑ t : α, g t) + f a + f b + f c := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hbc.symm,
      Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩),
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ a),
    ← Finset.add_sum_erase _ g (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    ← Finset.add_sum_erase _ g (Finset.mem_erase.mpr ⟨hbc.symm,
      Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩)]
  have hc : ∑ t ∈ ((Finset.univ.erase a).erase b).erase c, f t =
      ∑ t ∈ ((Finset.univ.erase a).erase b).erase c, g t :=
    Finset.sum_congr rfl fun t ht =>
      hrest t
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))).1
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase ht)).1 (Finset.mem_erase.mp ht).1
  rw [hc]; omega

/-- Cyclic shift permutation `t ↦ (t + i₀) % n` on `Fin n`. -/
def shiftPerm (n i₀ : ℕ) (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun t := ⟨(t.1 + i₀) % n, Nat.mod_lt _ hn⟩
  invFun t := ⟨(t.1 + (n - i₀ % n)) % n, Nat.mod_lt _ hn⟩
  left_inv t := by
    ext; dsimp; rw [Nat.add_mod ((t.1 + i₀) % n), Nat.mod_mod, ← Nat.add_mod]
    have hd := Nat.div_add_mod i₀ n; have hm := Nat.mod_lt i₀ hn
    have hsum : t.1 + i₀ + (n - i₀ % n) = t.1 + n * (i₀ / n) + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
  right_inv t := by
    ext; dsimp; rw [Nat.add_mod ((t.1 + (n - i₀ % n)) % n), Nat.mod_mod, ← Nat.add_mod]
    have hd := Nat.div_add_mod i₀ n; have hm := Nat.mod_lt i₀ hn
    have hsum : t.1 + (n - i₀ % n) + i₀ = t.1 + n * (i₀ / n) + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]

lemma shiftPerm_succMod (n i₀ : ℕ) (hn : 0 < n) (t : Fin n) :
    succMod n hn (shiftPerm n i₀ hn t) = shiftPerm n i₀ hn (succMod n hn t) := by
  ext; dsimp [succMod, shiftPerm]
  rw [Nat.add_mod ((t.1 + i₀) % n) 1, Nat.mod_mod, ← Nat.add_mod,
    Nat.add_mod ((t.1 + 1) % n) i₀, Nat.mod_mod, ← Nat.add_mod, Nat.add_right_comm t.1 i₀ 1]

lemma hamWt_shiftPerm {n : ℕ} (hn : 0 < n) (w : Fin n → Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) (i₀ : ℕ) :
    hamWt hn w ((shiftPerm n i₀ hn).trans π) = hamWt hn w π := by
  unfold hamWt
  refine Fintype.sum_equiv (shiftPerm n i₀ hn) _ _ fun t => ?_
  dsimp; rw [shiftPerm_succMod]

/-- Shortcut at index `0` of `π : Equiv.Perm (Fin n)` (`4 ≤ n`), yielding an `(n - 1)`-cycle. -/
def shortcutZero {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin n)) : SimpleCycle n (n - 1) where
  hL := by omega
  f t := π ⟨t.1 + 1, by omega⟩
  hinj a b h := by have h1 := congrArg Fin.val (π.injective h); ext; dsimp at h1; omega

lemma shortcutZero_wt {n : ℕ} (hn : 4 ≤ n) (w : Fin n → Fin n → ℕ) (π : Equiv.Perm (Fin n)) :
    cycWt w (shortcutZero hn π) + w (π ⟨n - 1, by omega⟩) (π ⟨0, by omega⟩) +
      w (π ⟨0, by omega⟩) (π ⟨1, by omega⟩) =
      hamWt (by omega) w π + w (π ⟨n - 1, by omega⟩) (π ⟨1, by omega⟩) := by
  let last' : Fin (n - 1) := ⟨n - 2, by omega⟩
  let z0 : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hz0_ne : z0 ≠ last := fun h => by have := congrArg Fin.val h; dsimp [z0, last] at this; omega
  rw [cycWt, ← Finset.add_sum_erase _ _ (Finset.mem_univ last'),
    hamWt, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hz0_ne.symm, Finset.mem_univ last⟩)]
  have hlast'_term : w ((shortcutZero hn π).f last') ((shortcutZero hn π).f (succMod (n - 1) (by omega) last')) =
      w (π ⟨n - 1, by omega⟩) (π ⟨1, by omega⟩) := by
    dsimp [shortcutZero]; rw [succMod_last (by omega) (by dsimp [last']; omega)]
    exact congrArg₂ (fun x y => w (π x) (π y)) (Fin.ext (by dsimp [last']; omega)) (Fin.ext rfl)
  have hz0_term : w (π z0) (π (succMod n (by omega) z0)) = w (π ⟨0, by omega⟩) (π ⟨1, by omega⟩) := by
    rw [succMod_of_lt (by omega) (by dsimp [z0]; omega)]
  have hlast_term : w (π last) (π (succMod n (by omega) last)) = w (π ⟨n - 1, by omega⟩) (π ⟨0, by omega⟩) := by
    rw [succMod_last (by omega) (by dsimp [last])]
  have hsum_eq : ∑ t ∈ Finset.univ.erase last',
        w ((shortcutZero hn π).f t) ((shortcutZero hn π).f (succMod (n - 1) (by omega) t)) =
      ∑ t ∈ (Finset.univ.erase z0).erase last, w (π t) (π (succMod n (by omega) t)) := by
    refine Finset.sum_bij (fun t _ => ⟨t.1 + 1, by omega⟩) ?_ ?_ ?_ ?_
    · intro t ht; have hv : t.1 ≠ n - 2 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      · intro h; have := congrArg Fin.val h; dsimp [last] at this; omega
      · intro h; have := congrArg Fin.val h; dsimp [z0] at this; omega
    · intro a _ b _ h; have := congrArg Fin.val h; ext; dsimp at this; omega
    · intro t ht
      have hvt_l : t.1 ≠ n - 1 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
      have hvt_z : t.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase ht)).1 (Fin.ext h)
      refine ⟨⟨t.1 - 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro h; have := congrArg Fin.val h; dsimp [last'] at this; omega
      · ext; dsimp; omega
    · intro t ht; have hv : t.1 ≠ n - 2 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
      dsimp [shortcutZero]; rw [succMod_of_lt (by omega) (by omega), succMod_of_lt (by omega) (by dsimp; omega)]
  rw [hlast'_term, hz0_term, hlast_term, hsum_eq]; omega

def tauFun (s t : ℕ) : ℕ := if 1 ≤ t ∧ t ≤ s then s + 1 - t else t

lemma tauFun_lt {n s : ℕ} (hsn : s + 2 ≤ n) (t : ℕ) (ht : t < n) : tauFun s t < n := by
  unfold tauFun; split_ifs <;> omega

lemma tauFun_invol (s t : ℕ) : tauFun s (tauFun s t) = t := by
  unfold tauFun; split_ifs <;> omega

/-- 2-opt involution `τ_s` reversing positions `1..s` (`2 ≤ s`, `s + 2 ≤ n`). -/
def tauPerm (n s : ℕ) (_hs2 : 2 ≤ s) (hsn : s + 2 ≤ n) : Equiv.Perm (Fin n) where
  toFun t := ⟨tauFun s t.1, tauFun_lt hsn t.1 t.isLt⟩
  invFun t := ⟨tauFun s t.1, tauFun_lt hsn t.1 t.isLt⟩
  left_inv t := Fin.ext (tauFun_invol s t.1)
  right_inv t := Fin.ext (tauFun_invol s t.1)

lemma tauPerm_val (n s : ℕ) (hs2 : 2 ≤ s) (hsn : s + 2 ≤ n) (t : Fin n) :
    (tauPerm n s hs2 hsn t).1 = tauFun s t.1 := rfl

def tauEdgePerm (n s : ℕ) (_hs2 : 2 ≤ s) (hsn : s + 2 ≤ n) : Equiv.Perm (Fin n) where
  toFun t := ⟨tauFun (s - 1) t.1, tauFun_lt (by omega) t.1 t.isLt⟩
  invFun t := ⟨tauFun (s - 1) t.1, tauFun_lt (by omega) t.1 t.isLt⟩
  left_inv t := Fin.ext (tauFun_invol (s - 1) t.1)
  right_inv t := Fin.ext (tauFun_invol (s - 1) t.1)

lemma tauEdgePerm_val (n s : ℕ) (hs2 : 2 ≤ s) (hsn : s + 2 ≤ n) (t : Fin n) :
    (tauEdgePerm n s hs2 hsn t).1 = tauFun (s - 1) t.1 := rfl

lemma hamWt_tauPerm {n s : ℕ} (hs2 : 2 ≤ s) (hsn : s + 2 ≤ n) (w : Fin n → Fin n → ℕ)
    (hw_sym : ∀ a b, w a b = w b a) (π : Equiv.Perm (Fin n)) :
    hamWt (by omega) w ((tauPerm n s hs2 hsn).trans π) +
      w (π ⟨0, by omega⟩) (π ⟨1, by omega⟩) + w (π ⟨s, by omega⟩) (π ⟨s + 1, by omega⟩) =
      hamWt (by omega) w π + w (π ⟨0, by omega⟩) (π ⟨s, by omega⟩) +
      w (π ⟨1, by omega⟩) (π ⟨s + 1, by omega⟩) := by
  let z0 : Fin n := ⟨0, by omega⟩; let vs : Fin n := ⟨s, by omega⟩
  have hz0_ne : z0 ≠ vs := fun h => by have := congrArg Fin.val h; dsimp [z0, vs] at this; omega
  let f : Fin n → ℕ := fun t =>
    w (π (tauPerm n s hs2 hsn t)) (π (tauPerm n s hs2 hsn (succMod n (by omega) t)))
  let g : Fin n → ℕ := fun t =>
    w (π (tauEdgePerm n s hs2 hsn t)) (π (succMod n (by omega) (tauEdgePerm n s hs2 hsn t)))
  have hsum_fg := sum_eq_add2_of_eq_outside z0 vs hz0_ne f g (fun t ht0 hts => by
    have hv0 : t.1 ≠ 0 := fun h => ht0 (Fin.ext h)
    have hvs : t.1 ≠ s := fun h => hts (Fin.ext h)
    dsimp [f, g]
    rcases (by omega : (1 ≤ t.1 ∧ t.1 ≤ s - 1) ∨ (s + 1 ≤ t.1 ∧ t.1 < n - 1) ∨ t.1 = n - 1)
      with h1 | h2 | h3
    · have hsuc := succMod_of_lt (by omega) (by omega : t.1 + 1 < n)
      have e1 : tauPerm n s hs2 hsn t = ⟨s + 1 - t.1, by omega⟩ :=
        Fin.ext (by rw [tauPerm_val]; unfold tauFun; rw [ite_eq_left (by omega)])
      have e2 : tauPerm n s hs2 hsn (succMod n (by omega) t) = ⟨s - t.1, by omega⟩ :=
        Fin.ext (by rw [hsuc, tauPerm_val]; unfold tauFun; rw [ite_eq_left (by dsimp; omega)]; dsimp; omega)
      have q1 : tauEdgePerm n s hs2 hsn t = ⟨s - t.1, by omega⟩ :=
        Fin.ext (by rw [tauEdgePerm_val]; unfold tauFun; rw [ite_eq_left h1]; dsimp; omega)
      have q2 : succMod n (by omega) (tauEdgePerm n s hs2 hsn t) = ⟨s + 1 - t.1, by omega⟩ :=
        Fin.ext (by rw [q1, succMod_of_lt (by omega) (by dsimp; omega)]; dsimp; omega)
      rw [e1, e2, q2, q1, hw_sym]
    · have hsuc := succMod_of_lt (by omega) (by omega : t.1 + 1 < n)
      have e1 : tauPerm n s hs2 hsn t = t := Fin.ext (by rw [tauPerm_val]; unfold tauFun; rw [ite_eq_right (by omega)])
      have e2 : tauPerm n s hs2 hsn (succMod n (by omega) t) = succMod n (by omega) t :=
        Fin.ext (by rw [hsuc, tauPerm_val]; unfold tauFun; rw [ite_eq_right (by dsimp; omega)])
      have q1 : tauEdgePerm n s hs2 hsn t = t := Fin.ext (by rw [tauEdgePerm_val]; unfold tauFun; rw [ite_eq_right (by omega)])
      rw [e1, e2, q1]
    · have hsuc := succMod_last (by omega) h3
      have e1 : tauPerm n s hs2 hsn t = t := Fin.ext (by rw [tauPerm_val]; unfold tauFun; rw [ite_eq_right (by omega)])
      have e2 : tauPerm n s hs2 hsn (succMod n (by omega) t) = ⟨0, by omega⟩ :=
        Fin.ext (by rw [hsuc, tauPerm_val]; unfold tauFun; rw [ite_eq_right (by dsimp; omega)])
      have q1 : tauEdgePerm n s hs2 hsn t = t := Fin.ext (by rw [tauEdgePerm_val]; unfold tauFun; rw [ite_eq_right (by omega)])
      rw [e1, e2, q1, hsuc])
  have hL : hamWt (by omega) w ((tauPerm n s hs2 hsn).trans π) = ∑ t : Fin n, f t := rfl
  have hR : hamWt (by omega) w π = ∑ t : Fin n, g t := by
    unfold hamWt; exact (Fintype.sum_equiv (tauEdgePerm n s hs2 hsn) _ _ (fun _ => rfl)).symm
  have hfa : f z0 = w (π ⟨0, by omega⟩) (π ⟨s, by omega⟩) := by
    dsimp [f]; rw [succMod_of_lt (by omega) (by dsimp [z0]; omega)]
    exact congrArg₂ (fun x y => w (π x) (π y))
      (Fin.ext (by rw [tauPerm_val]; unfold tauFun; rw [ite_eq_right (by dsimp [z0]; omega)]))
      (Fin.ext (by rw [tauPerm_val]; unfold tauFun; rw [ite_eq_left (by dsimp [z0]; omega)]; dsimp [z0]))
  have hfb : f vs = w (π ⟨1, by omega⟩) (π ⟨s + 1, by omega⟩) := by
    dsimp [f]; rw [succMod_of_lt (by omega) (by dsimp [vs]; omega)]
    exact congrArg₂ (fun x y => w (π x) (π y))
      (Fin.ext (by rw [tauPerm_val]; unfold tauFun; rw [ite_eq_left (by dsimp [vs]; omega)]; dsimp [vs]; omega))
      (Fin.ext (by rw [tauPerm_val]; unfold tauFun; rw [ite_eq_right (by dsimp [vs]; omega)]))
  have hga : g z0 = w (π ⟨0, by omega⟩) (π ⟨1, by omega⟩) := by
    dsimp [g]
    have q1 : tauEdgePerm n s hs2 hsn z0 = z0 := Fin.ext (by rw [tauEdgePerm_val]; unfold tauFun; rw [ite_eq_right (by dsimp [z0]; omega)])
    have q2 : succMod n (by omega) (tauEdgePerm n s hs2 hsn z0) = ⟨1, by omega⟩ :=
      Fin.ext (by rw [q1, succMod_of_lt (by omega) (by dsimp [z0]; omega)])
    rw [q2, q1]
  have hgb : g vs = w (π ⟨s, by omega⟩) (π ⟨s + 1, by omega⟩) := by
    dsimp [g]
    have q1 : tauEdgePerm n s hs2 hsn vs = vs := Fin.ext (by rw [tauEdgePerm_val]; unfold tauFun; rw [ite_eq_right (by dsimp [vs]; omega)])
    have q2 : succMod n (by omega) (tauEdgePerm n s hs2 hsn vs) = ⟨s + 1, by omega⟩ :=
      Fin.ext (by rw [q1, succMod_of_lt (by omega) (by dsimp [vs]; omega)])
    rw [q2, q1]
  rw [← hL, ← hR, hfa, hfb, hga, hgb] at hsum_fg; omega

def rhoFun (k t : ℕ) : ℕ := if t < k then t + 1 else if t = k then 0 else t
def rhoInvFun (k y : ℕ) : ℕ := if y = 0 then k else if y ≤ k then y - 1 else y

lemma rhoFun_lt {k N : ℕ} (hk : k < N) (t : ℕ) (ht : t < N) : rhoFun k t < N := by unfold rhoFun; split_ifs <;> omega
lemma rhoInvFun_lt {k N : ℕ} (hk : k < N) (y : ℕ) (hy : y < N) : rhoInvFun k y < N := by unfold rhoInvFun; split_ifs <;> omega
lemma rhoFun_left (k t : ℕ) : rhoInvFun k (rhoFun k t) = t := by
  rcases lt_trichotomy t k with h | h | h
  · have hr : rhoFun k t = t + 1 := by unfold rhoFun; exact ite_eq_left h
    rw [hr]; unfold rhoInvFun; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
  · subst h; have hr : rhoFun t t = 0 := by unfold rhoFun; simp
    rw [hr]; unfold rhoInvFun; simp
  · have hr : rhoFun k t = t := by unfold rhoFun; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hr]; unfold rhoInvFun; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma rhoFun_right (k y : ℕ) : rhoFun k (rhoInvFun k y) = y := by
  by_cases h0 : y = 0
  · subst h0; unfold rhoInvFun rhoFun; simp
  · by_cases hk : y ≤ k
    · have hi : rhoInvFun k y = y - 1 := by unfold rhoInvFun; rw [ite_eq_right h0, ite_eq_left hk]
      rw [hi]; unfold rhoFun; rw [ite_eq_left (by omega)]; omega
    · have hi : rhoInvFun k y = y := by unfold rhoInvFun; rw [ite_eq_right h0, ite_eq_right hk]
      rw [hi]; unfold rhoFun; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Relocation bijection `ρ_m` on `Fin (2 * m + 1)` (`2 ≤ m`) inserting `v₀` into `(v_m, v_{m+1})`. -/
def rhoPerm (m : ℕ) (_hm : 2 ≤ m) : Equiv.Perm (Fin (2 * m + 1)) where
  toFun t := ⟨rhoFun m t.1, rhoFun_lt (by omega) t.1 t.isLt⟩
  invFun y := ⟨rhoInvFun m y.1, rhoInvFun_lt (by omega) y.1 y.isLt⟩
  left_inv t := Fin.ext (rhoFun_left m t.1); right_inv y := Fin.ext (rhoFun_right m y.1)

lemma rhoPerm_val (m : ℕ) (hm : 2 ≤ m) (t : Fin (2 * m + 1)) : (rhoPerm m hm t).1 = rhoFun m t.1 := rfl

def rhoEdgePerm (m : ℕ) (_hm : 2 ≤ m) : Equiv.Perm (Fin (2 * m + 1)) where
  toFun t := ⟨rhoFun (m - 1) t.1, rhoFun_lt (by omega) t.1 t.isLt⟩
  invFun y := ⟨rhoInvFun (m - 1) y.1, rhoInvFun_lt (by omega) y.1 y.isLt⟩
  left_inv t := Fin.ext (rhoFun_left (m - 1) t.1); right_inv y := Fin.ext (rhoFun_right (m - 1) y.1)

lemma rhoEdgePerm_val (m : ℕ) (hm : 2 ≤ m) (t : Fin (2 * m + 1)) : (rhoEdgePerm m hm t).1 = rhoFun (m - 1) t.1 := rfl

lemma hamWt_rhoPerm {m : ℕ} (hm : 2 ≤ m) (w : Fin (2 * m + 1) → Fin (2 * m + 1) → ℕ)
    (π : Equiv.Perm (Fin (2 * m + 1))) :
    hamWt (by omega) w ((rhoPerm m hm).trans π) +
      w (π ⟨2 * m, by omega⟩) (π ⟨0, by omega⟩) +
      w (π ⟨0, by omega⟩) (π ⟨1, by omega⟩) + w (π ⟨m, by omega⟩) (π ⟨m + 1, by omega⟩) =
      hamWt (by omega) w π + w (π ⟨2 * m, by omega⟩) (π ⟨1, by omega⟩) +
      w (π ⟨m, by omega⟩) (π ⟨0, by omega⟩) + w (π ⟨0, by omega⟩) (π ⟨m + 1, by omega⟩) := by
  let vm1 : Fin (2 * m + 1) := ⟨m - 1, by omega⟩; let vm : Fin (2 * m + 1) := ⟨m, by omega⟩
  let vlast : Fin (2 * m + 1) := ⟨2 * m, by omega⟩
  have hne1 : vm1 ≠ vm := fun h => by have := congrArg Fin.val h; dsimp [vm1, vm] at this; omega
  have hne2 : vm1 ≠ vlast := fun h => by have := congrArg Fin.val h; dsimp [vm1, vlast] at this; omega
  have hne3 : vm ≠ vlast := fun h => by have := congrArg Fin.val h; dsimp [vm, vlast] at this; omega
  let f : Fin (2 * m + 1) → ℕ := fun t => w (π (rhoPerm m hm t)) (π (rhoPerm m hm (succMod (2 * m + 1) (by omega) t)))
  let g : Fin (2 * m + 1) → ℕ := fun t => w (π (rhoEdgePerm m hm t)) (π (succMod (2 * m + 1) (by omega) (rhoEdgePerm m hm t)))
  have hsum_fg := sum_eq_add3_of_eq_outside vm1 vm vlast hne1 hne2 hne3 f g (fun t ht1 htm htl => by
    have hv1 : t.1 ≠ m - 1 := fun h => ht1 (Fin.ext h)
    have hvm : t.1 ≠ m := fun h => htm (Fin.ext h)
    have hvl : t.1 ≠ 2 * m := fun h => htl (Fin.ext h)
    have hsuc := succMod_of_lt (by omega) (by omega : t.1 + 1 < 2 * m + 1)
    dsimp [f, g]
    rcases (by omega : t.1 < m - 1 ∨ m + 1 ≤ t.1) with hlow | hhi
    · have e1 : rhoPerm m hm t = ⟨t.1 + 1, by omega⟩ := Fin.ext (by rw [rhoPerm_val]; unfold rhoFun; rw [ite_eq_left (by omega)])
      have e2 : rhoPerm m hm (succMod (2 * m + 1) (by omega) t) = ⟨t.1 + 2, by omega⟩ :=
        Fin.ext (by rw [hsuc, rhoPerm_val]; unfold rhoFun; rw [ite_eq_left (by dsimp; omega)])
      have q1 : rhoEdgePerm m hm t = ⟨t.1 + 1, by omega⟩ := Fin.ext (by rw [rhoEdgePerm_val]; unfold rhoFun; rw [ite_eq_left hlow])
      have q2 : succMod (2 * m + 1) (by omega) (rhoEdgePerm m hm t) = ⟨t.1 + 2, by omega⟩ :=
        Fin.ext (by rw [q1, succMod_of_lt (by omega) (by dsimp; omega)])
      rw [e1, e2, q2, q1]
    · have e1 : rhoPerm m hm t = t := Fin.ext (by rw [rhoPerm_val]; unfold rhoFun; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      have e2 : rhoPerm m hm (succMod (2 * m + 1) (by omega) t) = succMod (2 * m + 1) (by omega) t :=
        Fin.ext (by rw [hsuc, rhoPerm_val]; unfold rhoFun; rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)])
      have q1 : rhoEdgePerm m hm t = t := Fin.ext (by rw [rhoEdgePerm_val]; unfold rhoFun; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      rw [e1, e2, q1])
  have hL : hamWt (by omega) w ((rhoPerm m hm).trans π) = ∑ t : Fin (2 * m + 1), f t := rfl
  have hR : hamWt (by omega) w π = ∑ t : Fin (2 * m + 1), g t := by
    unfold hamWt; exact (Fintype.sum_equiv (rhoEdgePerm m hm) _ _ (fun _ => rfl)).symm
  have hfa : f vm1 = w (π ⟨m, by omega⟩) (π ⟨0, by omega⟩) := by
    dsimp [f]; rw [succMod_of_lt (by omega) (by dsimp [vm1]; omega)]
    exact congrArg₂ (fun x y => w (π x) (π y))
      (Fin.ext (by rw [rhoPerm_val]; unfold rhoFun; rw [ite_eq_left (by dsimp [vm1]; omega)]; dsimp [vm1]; omega))
      (Fin.ext (by rw [rhoPerm_val]; unfold rhoFun; rw [ite_eq_right (by dsimp [vm1]; omega), ite_eq_left (by dsimp [vm1]; omega)]; rfl))
  have hfb : f vm = w (π ⟨0, by omega⟩) (π ⟨m + 1, by omega⟩) := by
    dsimp [f]; rw [succMod_of_lt (by omega) (by dsimp [vm]; omega)]
    exact congrArg₂ (fun x y => w (π x) (π y))
      (Fin.ext (by rw [rhoPerm_val]; unfold rhoFun; rw [ite_eq_right (by dsimp [vm]; omega), ite_eq_left rfl]; rfl))
      (Fin.ext (by rw [rhoPerm_val]; unfold rhoFun; rw [ite_eq_right (by dsimp [vm]; omega), ite_eq_right (by dsimp [vm]; omega)]))
  have hfc : f vlast = w (π ⟨2 * m, by omega⟩) (π ⟨1, by omega⟩) := by
    dsimp [f]; rw [succMod_last (by omega) (by dsimp [vlast])]
    exact congrArg₂ (fun x y => w (π x) (π y))
      (Fin.ext (by rw [rhoPerm_val]; unfold rhoFun; rw [ite_eq_right (by dsimp [vlast]; omega), ite_eq_right (by dsimp [vlast]; omega)]))
      (Fin.ext (by rw [rhoPerm_val]; unfold rhoFun; rw [ite_eq_left (by dsimp; omega)]))
  have hga : g vm1 = w (π ⟨0, by omega⟩) (π ⟨1, by omega⟩) := by
    dsimp [g]
    have q1 : rhoEdgePerm m hm vm1 = ⟨0, by omega⟩ :=
      Fin.ext (by rw [rhoEdgePerm_val]; unfold rhoFun; rw [ite_eq_right (by dsimp [vm1]; omega), ite_eq_left rfl])
    have q2 : succMod (2 * m + 1) (by omega) (rhoEdgePerm m hm vm1) = ⟨1, by omega⟩ :=
      Fin.ext (by rw [q1, succMod_of_lt (by omega) (by dsimp; omega)])
    exact congrArg₂ (fun x y => w (π x) (π y)) (Fin.ext (by rw [q1]; rfl)) (Fin.ext (by rw [q2]))
  have hgb : g vm = w (π ⟨m, by omega⟩) (π ⟨m + 1, by omega⟩) := by
    dsimp [g]
    have q1 : rhoEdgePerm m hm vm = vm :=
      Fin.ext (by rw [rhoEdgePerm_val]; unfold rhoFun; rw [ite_eq_right (by dsimp [vm]; omega), ite_eq_right (by dsimp [vm]; omega)])
    have q2 : succMod (2 * m + 1) (by omega) (rhoEdgePerm m hm vm) = ⟨m + 1, by omega⟩ :=
      Fin.ext (by rw [q1, succMod_of_lt (by omega) (by dsimp [vm]; omega)])
    exact congrArg₂ (fun x y => w (π x) (π y)) (Fin.ext (by rw [q1])) (Fin.ext (by rw [q2]))
  have hgc : g vlast = w (π ⟨2 * m, by omega⟩) (π ⟨0, by omega⟩) := by
    dsimp [g]
    have q1 : rhoEdgePerm m hm vlast = vlast :=
      Fin.ext (by rw [rhoEdgePerm_val]; unfold rhoFun; rw [ite_eq_right (by dsimp [vlast]; omega), ite_eq_right (by dsimp [vlast]; omega)])
    have q2 : succMod (2 * m + 1) (by omega) (rhoEdgePerm m hm vlast) = ⟨0, by omega⟩ :=
      Fin.ext (by rw [q1, succMod_last (by omega) (by dsimp [vlast])])
    exact congrArg₂ (fun x y => w (π x) (π y)) (Fin.ext (by rw [q1])) (Fin.ext (by rw [q2]; rfl))
  rw [← hL, ← hR, hfa, hfb, hfc, hga, hgb, hgc] at hsum_fg; omega

/-- Mod-2 telescoping identity: `∑_{i < q} (g i + g (i + 1)) ≡ g 0 + g q [MOD 2]`. -/
lemma sum_range_add_succ_mod_two (g : ℕ → ℕ) :
    ∀ q : ℕ, (∑ i ∈ Finset.range q, (g i + g (i + 1))) % 2 = (g 0 + g q) % 2
  | 0 => by simp; omega
  | q + 1 => by rw [Finset.sum_range_succ]; have ih := sum_range_add_succ_mod_two g q; omega

/-- Congruence of a finite sum modulo 2 from pointwise congruence modulo 2. -/
lemma sum_mod_two_congr {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ s, f x % 2 = g x % 2) : (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, g x) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha' := h a (Finset.mem_insert_self a s)
    have ih' := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    omega
end
end KGen
