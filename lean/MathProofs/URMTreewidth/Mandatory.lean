import MathProofs.URMTreewidth.Recover
import Mathlib

namespace URMTreewidth
open Finset

variable {V : Type*} [LinearOrder V]

/-- One additional required edge outweighs any possible objective swing. -/
def forceWeight (w : Sym2 V → ℤ) (A R : Finset (Sym2 V)) (e : Sym2 V) : ℤ :=
  w e + if e ∈ R then 2 * (∑ f ∈ A, |w f|) + 1 else 0

def recoverRequired (w : Sym2 V → ℤ) (td : NiceTD V) (es : List (Sym2 V))
    (R : Finset (Sym2 V)) : Option (Finset (Sym2 V)) :=
  let M := recoverSigned (forceWeight w es.toFinset R) td es
  if R ⊆ M then some M else none

theorem forceWeight_eq (w : Sym2 V → ℤ) (A R M : Finset (Sym2 V)) :
    signedWeight (forceWeight w A R) M =
      signedWeight w M + ((M ∩ R).card : ℤ) * (2 * (∑ f ∈ A, |w f|) + 1) := by
  unfold signedWeight forceWeight
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  simp [Finset.filter_mem_eq_inter]

theorem forced_comparison (w : Sym2 V → ℤ) {A R M N : Finset (Sym2 V)}
    (hm : M ⊆ A) (hn : N ⊆ A) (hr : R ⊆ N)
    (h : signedWeight (forceWeight w A R) N ≤ signedWeight (forceWeight w A R) M) :
    R ⊆ M ∧ signedWeight w N ≤ signedWeight w M := by
  rw [forceWeight_eq,forceWeight_eq,inter_eq_right.mpr hr] at h
  have bound (P : Finset (Sym2 V)) (hp : P ⊆ A) :
      |signedWeight w P| ≤ ∑ f ∈ A, |w f| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg hp
      (fun _ _ _ => abs_nonneg _))
  have sub : R ⊆ M := by
    by_contra miss
    have lt : (M ∩ R).card < R.card := card_lt_card
      ⟨inter_subset_right, fun hsub => miss (hsub.trans inter_subset_left)⟩
    have gap : ((M ∩ R).card : ℤ) + 1 ≤ R.card := by omega
    have pos : 0 ≤ ∑ f ∈ A, |w f| := (abs_nonneg _).trans (bound M hm)
    have mul := mul_le_mul_of_nonneg_right gap
      (show 0 ≤ 2 * (∑ f ∈ A, |w f|) + 1 by omega)
    linarith [(abs_le.mp (bound M hm)).2,(abs_le.mp (bound N hn)).1]
  rw [inter_eq_right.mpr sub] at h
  exact ⟨sub,le_of_add_le_add_right h⟩

variable [Fintype V] {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}

theorem recoverRequired_spec (h : NiceTD.RootValid G t td) (w : Sym2 V → ℤ)
    (es : List (Sym2 V)) (R : Finset (Sym2 V)) :
    match recoverRequired w td es R with
    | none => ¬ ∃ N ⊆ es.toFinset, IsUniquelyRestricted G N ∧ R ⊆ N
    | some M => M ⊆ es.toFinset ∧ IsUniquelyRestricted G M ∧ R ⊆ M ∧
        ∀ N ⊆ es.toFinset, IsUniquelyRestricted G N → R ⊆ N →
          signedWeight w N ≤ signedWeight w M := by
  obtain ⟨hm,hu,_,best⟩ := recoverSigned_spec h (forceWeight w es.toFinset R) es
  unfold recoverRequired
  dsimp only
  split_ifs
  next yes =>
    exact ⟨hm,hu,yes,fun N hn hN hr => (forced_comparison w hm hn hr (best N hn hN)).2⟩
  next no =>
    rintro ⟨N,hn,hN,hr⟩
    exact no (forced_comparison w hm hn hr (best N hn hN)).1

end URMTreewidth
