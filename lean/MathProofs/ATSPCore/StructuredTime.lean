import MathProofs.ATSPCore.CertifiedRun

/-! The binomial and overlay estimates now bound ticks in the
streaming model including rejected settings, both guards, setup, scalar
operations and all minima. The local mask and controller fees and the
nonuniformity of Kit remain explicit limitations of this model. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def FitsBudget (e : ℕ) := ∀ n a b L m N : ℕ, n ≤ N → a ≤ N → b ≤ N → L ≤ n → m ≤ n →
    budget n a b L m ≤ (N+2)^e

variable [Fintype V] [Fintype I] [Nontrivial V]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I
variable {S : Finset V} {N : Network V I} {wgt D : V → V → ℤ} {E : V → V → Prop}

theorem plain_run {e : ℕ} (poly : FitsBudget e) (c : Kit V I b 0)
    (rep : Factors N S wgt) (hp : 2*(univ \ S).card ≤ S.card)
    (rate : Bounded (N.overlay wgt S (fun _ _ => False) wgt) (2^b)) :
    let m := (univ \ S).card
    let j : Job V I b := ⟨_,rate⟩
    PricedRun j S c wgt
      (S.card.choose m * (36:ℚ)^m * (allowance N₀ A₀ 0 (Nat.clog 2 (2*m)) : ℚ))
      ((inputBits N₀ A₀ b+2)^e) := by
  obtain ⟨hn,ha,hb⟩ := input_majorizes (n := N₀) Fintype.card_pos A₀ b
  exact large_run ⟨_,rate⟩ S c (Stream.plain_optimum rep hp)
    ((S.card.choose (univ \ S).card : ℚ)*36^(univ \ S).card)
    (fun _ _ _ hs => plain hp (by simpa using hs))
    (poly _ _ _ _ _ _ hn ha hb (Nat.zero_le _) (card_le_univ _))

theorem overlay_run {e : ℕ} (poly : FitsBudget e) (c : Kit V I b L)
    (rep : (N.overlay wgt S E D).represents wgt) (hd : starts E S (L+1) = ∅)
    (hp : 2*((L+1)*(univ \ S).card) ≤ S.card)
    (hL : L ≤ N₀) (rate : Bounded (N.overlay wgt S E D) (2^b)) {t : ℚ} (ht : 0 < t) :
    let m := (univ \ S).card
    let h := (L+1)*m
    let j : Job V I b := ⟨_,rate⟩
    PricedRun j S c wgt
      (S.card.choose h * (4:ℚ)^(m+h) * (1+t)^h * (1+1/(4*t))^m *
        (allowance N₀ A₀ L (levels S L) : ℚ)) ((inputBits N₀ A₀ b+2)^e) := by
  obtain ⟨hn,ha,hb⟩ := input_majorizes (n := N₀) Fintype.card_pos A₀ b
  have eq := card_sdiff_add_card_inter (univ : Finset V) S
  rw [univ_inter,card_univ] at eq
  have pos : 1 < N₀ := Fintype.one_lt_card
  have big : (L+1)*(univ \ S).card < S.card := by
    have : (univ \ S).card ≤ (L+1)*(univ \ S).card := factor (by omega) _
    omega
  exact large_run ⟨_,rate⟩ S c (Stream.overlay_optimum hd big rep) _
    (fun _ _ hm hh => branch_tilt hp hh hm ht)
    (poly _ _ _ _ _ _ hn ha hb hL (card_le_univ _))

/-- One exponent for all widths and all lengths, chosen before the
label types, before the program and before its signed input data. -/
theorem structured_time :
    ∃ e : ℕ, ∀ (V I : Type) [Fintype V] [Fintype I] [Nontrivial V] (b : ℕ),
      ∃ c : Kit V I b 0, ∀ (N : Network V I) (wgt : V → V → ℤ) (S : Finset V),
        Factors N S wgt → 2*(univ \ S).card ≤ S.card →
        ∀ rate : Bounded (N.overlay wgt S (fun _ _ => False) wgt) (2^b),
          let n := Fintype.card V
          let a := Fintype.card I
          let m := (univ \ S).card
          PricedRun (⟨_,rate⟩ : Job V I b) S c wgt
            (S.card.choose m * (36:ℚ)^m * (allowance n a 0 (Nat.clog 2 (2*m)) : ℚ))
            ((inputBits n a b+2)^e) := by
  obtain ⟨e,h⟩ := polynomial
  refine ⟨e,?_⟩
  intro V I fv fi nt b
  obtain ⟨c⟩ := toolkit V I b 0
  exact ⟨c,fun _ _ _ rep hp rate => plain_run h c rep hp rate⟩

end ATSPCore.Meter
