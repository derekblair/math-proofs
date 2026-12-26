import MathProofs.ATSPCore.PricePins

/-! Stream pin sets and port links at their actual depths. The cap
uses the number of ports and therefore also handles empty guesses. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def pinStreamCap (n a b L k : ℕ) :=
  seqCap (n*n) (outWidth n b) (ledger n a L) a (pinCap n a b L k)

def linkStreamCap (n a b L k : ℕ) :=
  seqCap (a*a) (outWidth n b) (ledger n a L) a (pinStreamCap n a b L k)

def priceCap (n a b L k : ℕ) :=
  allCap a (outWidth n b) (ledger n a L) (linkStreamCap n a b L k)

lemma small_bound [Fintype X] (c : Arithmetic b) (d : ℕ)
    (f : Finset X → Run (Scalar b)) (g : Finset X → Option ℤ)
    (hk : k ≤ m) (pos : 1 ≤ w) (h : ∀ S ∈ smallSets X k, FitsRun (f S) (g S) w p) :
    FitsRun (sequence c d univ ∅ insert k f) (Stream.small X k g)
      ((Fintype.card X+1)^m*w) (seqCap (Fintype.card X) b d m p) := by
  have t := sequence_bound c d univ ∅ insert k f g pos h
  rw [card_univ] at t
  exact t.lift (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hk))
    (seqCap.mono hk le_rfl)

variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I
variable (c : Kit V I b L) (j : Job V I b) (dta : Packet V I b) (P : Parts V) (A : Finset I)
  (W : Finset (I × I)) (B : Finset (V × V))

def addItem (x : X) (A : Finset X) := insert x A

def priceLinks (k : ℕ) :=
  sequence c.big (ledger N₀ A₀ L) univ ∅ addItem W.card (fun B => pricePins c dta P A W B k)

def priceActive (k : ℕ) :=
  sequence c.big (ledger N₀ A₀ L) univ ∅ addItem (A.card-1) (fun W => priceLinks c dta P A W k)

def price (k : ℕ) :=
  allSub c.big (ledger N₀ A₀ L) univ.toList (fun A => priceActive c dta P A k)

variable {P}

theorem price_ok {S : Finset V} (sh : P.Shape S L)
    (size : P.letters.card ≤ 2^k) (pos : 1 ≤ w) (count : visits P k ≤ w) :
    FitsRun (price c j P k) (Stream.price j.N S P L k)
      (extras N₀ A₀ L*w) (priceCap N₀ A₀ b L k) := by
  let r := rowsWeight N₀ A₀ L*w
  let z := (N₀*N₀+1)^A₀*r
  let t := (A₀*A₀+1)^A₀*z
  have hr : 1 ≤ r := positive_mul rows_pos pos
  have hz : 1 ≤ z := positive_mul (Nat.one_le_pow _ _ (by omega)) hr
  have ht : 1 ≤ t := positive_mul (Nat.one_le_pow _ _ (by omega)) hz
  have pin (A : Finset I) (W : Finset (I × I)) (hw : W ∈ smallSets (I × I) (A.card-1)) :
      FitsRun (priceLinks c j P A W k) (Stream.small (V × V) W.card
        (fun B => pinsValue j P A W B k L)) z (pinStreamCap N₀ A₀ b L k) := by
    have hW := small_size hw
    have ha := card_le_univ A
    have h := small_bound c.big (ledger N₀ A₀ L) _ _ (show W.card ≤ A₀ by omega)
      hr (fun B hb => pricePins_ok c j (Parts.square sh) hw hb size pos count)
    rw [Fintype.card_prod] at h
    exact h
  have active (A : Finset I) :
      FitsRun (priceActive c j P A k) (Stream.small (I × I) (A.card-1)
        (fun W => Stream.small (V × V) W.card (fun B => pinsValue j P A W B k L)))
        t (linkStreamCap N₀ A₀ b L k) := by
    have h := small_bound c.big (ledger N₀ A₀ L) _ _
      ((Nat.sub_le A.card 1).trans (card_le_univ _)) hz (pin A)
    rw [Fintype.card_prod] at h
    exact h
  have all := all_bound c.big (ledger N₀ A₀ L) (univ : Finset I).toList _ _ ht active
  rw [length_toList,card_univ] at all
  rw [Stream.price,ite_eq_left sh]
  have eq : extras N₀ A₀ L*w = 2^A₀*t := by
    simp only [extras,t,z,r,rowsWeight,rowAlphabet,rowDepth,mul_assoc]
  rw [eq]
  exact all

end ATSPCore.Meter
