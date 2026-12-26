import MathProofs.ATSPCore.Budget

/-! An attained minimum together with a time and space guarantee in
the charged streaming model. The instruction lists are dimension-specific. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I

def PricedRun (j : Job V I b) (S : Finset V) (c : Kit V I b L) (wgt : V → V → ℤ)
    (rate : ℚ) (p : ℕ) :=
  let r := optimize c j S
  (∃ z, Minimum wgt z ∧ Safe (outWidth N₀ b) z ∧ r.value = packed _ z) ∧
  (r.ticks : ℚ) ≤ rate*p ∧ r.peak + programSize N₀ A₀ b ≤ p

def allowance (n a L k : ℕ) := (n+a+1)^(17*a*(L+1)) * logTerm k

lemma allowance_ok (hn : 1 ≤ n) (a L k : ℕ) : loadFactor n a L k ≤ allowance n a L k :=
  Nat.mul_le_mul_right _ (Stream.extras_bound n a L hn)

theorem priced (j : Job V I b) (S : Finset V) (c : Kit V I b L) {wgt : V → V → ℤ}
    (optimal : Minimum wgt (Stream.optimize j.N S L)) (B R : ℚ)
    (bound : ∀ d s, d ≤ (univ \ S).card → d+s ≤ (L+1)*(univ \ S).card →
      branch S.card (univ \ S).card d s ≤ B)
    (le : B*(loadFactor N₀ A₀ L (levels S L) : ℚ) ≤ R)
    (cap : budget N₀ A₀ b L (univ \ S).card ≤ p) :
    PricedRun j S c wgt R p := by
  obtain ⟨e,s,t,u⟩ := resources c j S B bound
  have h : limit V I S b L + programSize N₀ A₀ b ≤ p :=
    (budget_large ..).trans cap
  have hp : 0 ≤ B := by
    exact le_trans (by unfold branch; positivity) (bound 0 0 (by omega) (by simp))
  refine ⟨⟨_,optimal,s,e⟩,t.trans ?_,(Nat.add_le_add_right u _).trans h⟩
  exact mul_le_mul le (Nat.cast_le.mpr (by omega)) (by positivity)
    ((by positivity : 0 ≤ B * (loadFactor N₀ A₀ L (levels S L) : ℚ)).trans le)

theorem large_run [Nonempty V] (j : Job V I b) (S : Finset V) (c : Kit V I b L)
    {wgt : V → V → ℤ} (optimal : Minimum wgt (Stream.optimize j.N S L)) (B : ℚ)
    (bound : ∀ d s, d ≤ (univ \ S).card → d+s ≤ (L+1)*(univ \ S).card →
      branch S.card (univ \ S).card d s ≤ B)
    (cap : budget N₀ A₀ b L (univ \ S).card ≤ p) :
    PricedRun j S c wgt (B*(allowance N₀ A₀ L (levels S L) : ℚ)) p := by
  have hp : 0 ≤ B := le_trans (by unfold branch; positivity) (bound 0 0 (by omega) (by simp))
  exact priced j S c optimal B _ bound
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (allowance_ok Fintype.card_pos ..)) hp) cap

end ATSPCore.Meter
