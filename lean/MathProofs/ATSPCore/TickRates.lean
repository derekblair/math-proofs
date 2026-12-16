import MathProofs.ATSPCore.Optimization
import MathProofs.ATSPCore.CallRates

/-! The five rational rates for the complete charged schedule. The
multiplicative factor is the working bound, independent of the number of
guesses. The estimates include generator, rejection and pruning costs. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

lemma load_le (n m a L : ℕ) (pos : 1 ≤ n) :
    loadFactor n a L (Nat.clog 2 ((L+2)*m)) ≤ Stream.overhead n m a L := by
  apply le_trans _ (factor (positive_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _)) _)
  unfold loadFactor logTerm
  apply Nat.mul_le_mul_right
  exact (Stream.extras_bound _ _ _ pos).trans (factor (by decide : 1 ≤ 2) _)

variable [Fintype V] [Fintype I] [Nonempty V]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I
variable (c : Kit V I b L) (j : Job V I b) (S : Finset V)

theorem ticks_rate (h : Stream.Room N₀ A₀) (hl : L ≤ 1)
    {B R : ℚ} (hb : 0 ≤ B) (hr : B*(1+1/4096) ≤ R)
    (bound : ∀ d s, d ≤ (univ \ S).card → d+s ≤ (L+1)*(univ \ S).card →
      branch S.card (univ \ S).card d s ≤ B^((univ \ S).card+S.card)) :
    ((optimize c j S).ticks : ℚ) ≤ R^N₀ * limit V I S b L := by
  have ht := (resources c j S _ bound).2.2.1
  have eq := card_sdiff_add_card_inter (univ : Finset V) S
  rw [univ_inter,card_univ] at eq
  rw [eq] at ht
  have le : (loadFactor N₀ A₀ L (levels S L) : ℚ) ≤ (1+1/4096)^N₀ :=
    (Nat.cast_le.mpr (load_le N₀ (univ \ S).card A₀ L Fintype.card_pos)).trans
      (Stream.absorb (card_le_univ _) hl h)
  apply ht.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_left le (by positivity)).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hr _

theorem five_rates (plainKit : Kit V I b 0) (dagKit : Kit V I b 1)
    (h : Stream.Room N₀ A₀) :
    let p := S.card
    let m := (univ \ S).card
    let f := limit V I S b 0
    let g := limit V I S b 1
    let x := (optimize plainKit j S).ticks
    let y := (optimize dagKit j S).ticks
    (9*m ≤ p → (x : ℚ) ≤ (1960/1000)^N₀ * f) ∧
    (3*m ≤ p → (x : ℚ) ≤ (3951/1000)^N₀ * f) ∧
    (747*m ≤ 253*p → (x : ℚ) ≤ (3998/1000)^N₀ * f) ∧
    (17*m ≤ 3*p → (y : ℚ) ≤ (3841/1000)^N₀ * g) ∧
    (47*m ≤ 3*p → (y : ℚ) ≤ (1968/1000)^N₀ * g) := by
  dsimp only
  refine ⟨fun hp => ?_,fun hp => ?_,fun hp => ?_,fun hp => ?_,fun hp => ?_⟩
  · apply ticks_rate plainKit j S h (by decide) (B := 1959/1000) (by norm_num) (by norm_num)
    exact fun _ _ _ hs => plain90 (by omega) (by simpa using hs)
  · apply ticks_rate plainKit j S h (by decide) (B := 79/20) (by norm_num) (by norm_num)
    exact fun _ _ _ hs => plain75 (by omega) (by simpa using hs)
  · apply ticks_rate plainKit j S h (by decide) (B := 799/200) (by norm_num) (by norm_num)
    exact fun _ _ _ hs => plain747 hp (by simpa using hs)
  · apply ticks_rate dagKit j S h (by decide) (B := 96/25) (by norm_num) (by norm_num)
    exact fun _ _ hd hs => overlay85 hp hs hd
  · apply ticks_rate dagKit j S h (by decide) (B := 1967/1000) (by norm_num) (by norm_num)
    exact fun _ _ hd hs => overlay94 hp hs hd

end ATSPCore.Meter
