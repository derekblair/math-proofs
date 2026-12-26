import MathProofs.ATSPCore.Optimization
import MathProofs.ATSPCore.FallbackBill

/-! Dispatch the encoded price routines, including a zero-label or
singleton instance. The leading factor is used only in the analysis. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def scale (n p m a L : ℕ) :=
  if 1 < n then
    if (L+1)*m < p then
      (max_leading p m L).choose * loadFactor n a L (Nat.clog 2 ((L+2)*m))
    else fallWeight n
  else 1

lemma scale_pos (n p m a L : ℕ) : 1 ≤ scale n p m a L := by
  unfold scale
  split_ifs
  · exact positive_mul (max_leading p m L).choose_spec.1.pos (load_pos ..)
  · exact fall_pos _
  exact le_rfl

def dispatchCap (n a b L m : ℕ) :=
  ledger n a L + (workCap n a b L (Nat.clog 2 ((L+2)*m)) + fallCap n b + (outWidth n b+2))

variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I
variable (c : Kit V I b (cap V L)) (S : Finset V) (wgt : V → V → ℤ)
  (h : ∀ x y, |wgt x y| ≤ 2^b)

def chooseRun (c : Kit V I b L) (S : Finset V) (data : MatrixBits V b) (j : Packet V I b) :=
  Run.pre (ledger N₀ A₀ L) (ledger N₀ A₀ L)
    (if ht : 1 < N₀ then
      if (L+1)*(univ \ S).card < S.card then optimize c j S
      else fallback c data (Classical.choice (Fintype.card_pos_iff.mp (by omega)))
    else literal (outWidth N₀ b) (some 0))

include h in
theorem dispatch_ok (N : Network V I) (E : V → V → Prop) (D : V → V → ℤ)
    (rate : Bounded (N.overlay wgt S E D) (2^b)) :
    let m := (univ \ S).card
    FitsRun (chooseRun c S (prices b wgt) (⟨_,rate⟩ : Job V I b)) (dispatch N wgt S L E D)
      (scale N₀ S.card m A₀ (cap V L)) (dispatchCap N₀ A₀ b (cap V L) m) := by
  dsimp only [chooseRun,dispatchCap]
  apply FitsRun.pay _ (scale_pos ..)
  rw [dispatch,scale]
  by_cases ht : 1 < N₀
  · rw [dite_eq_left ht,dite_eq_left ht,ite_eq_left ht]
    by_cases big : (cap V L+1)*(univ \ S).card < S.card
    · rw [ite_eq_left big,ite_eq_left big,ite_eq_left big]
      exact (optimize_ok c ⟨_,rate⟩ S (max_leading ..).choose_spec.1).lift le_rfl
        ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
    rw [ite_eq_right big,ite_eq_right big,ite_eq_right big]
    exact (fallback_ok c h _).lift le_rfl
      ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  rw [dite_eq_right ht,dite_eq_right ht,ite_eq_right ht]
  simp only [FitsRun,one_mul]
  exact (literal_ok (x := some 0) (safe_zero _)).mono (Nat.le_add_left ..) (Nat.le_add_left ..)

end ATSPCore.Meter
