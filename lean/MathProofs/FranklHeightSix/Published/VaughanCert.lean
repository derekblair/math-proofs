import MathProofs.FranklHeightSix.Published.PairCollapse

/-!
# Kernel-verified Poonen certificates for Vaughan's three-sets theorem

Proves that every nonempty union-closed `A`-closed bitmask family has nonnegative total weighted
share for each of the five isomorphism types of three distinct 3-sets sharing a common point
(Vaughan 2004, *Three-sets in a union-closed family*, JCMCC 49):

1. `K₃` (`m = 4`, `w = [1, 1, 1, 1]`): 19 search nodes.
2. `K₁,₃` (`m = 5`, `w = [3, 3, 2, 2, 2]`): 287 search nodes.
3. `P₄` (`m = 5`, `w = [4, 2, 3, 3, 2]`): 249 search nodes.
4. `P₃ + K₂` (`m = 6`, `w = [10, 5, 8, 5, 5, 5]`): single pair-collapse (`k = 4`), max 306 nodes.
5. `3K₂` (`m = 7`, `w = [2, 1, 1, 1, 1, 1, 1]`): double pair-collapse (`k = 5`, then `rotTop3` and
   `k = 4`), max 486 nodes.

Every certificate reduces in the Lean kernel purely by `rfl` under default heartbeats.
-/

namespace FranklHeightSix

namespace VaughanCert

open Finset Poonen

/-! ### Common bitmask-weight helpers -/

/-- Build the negative-share list filtered against a forbidden bitmask `forbid`. -/
def mkNegF (shN : ℕ → ℕ) (forbid : ℕ) (ord : List ℕ) : List (ℕ × ℕ × ℕ) :=
  ord.filterMap fun x =>
    let n := shN x
    if Nat.blt 0 n && Nat.beq (Nat.land forbid (Nat.shiftLeft 1 x)) 0 then
      some (x, Nat.shiftLeft 1 x, n)
    else none

theorem mem_mkNegF {shN : ℕ → ℕ} {forbid : ℕ} {ord : List ℕ} {x : ℕ}
    (hx : x ∈ ord) (hpos : 0 < shN x) (hforb : forbid.testBit x = false) :
    (x, Nat.shiftLeft 1 x, shN x) ∈ mkNegF shN forbid ord := by
  unfold mkNegF
  rw [List.mem_filterMap]
  refine ⟨x, hx, ?_⟩
  have h1 : Nat.blt 0 (shN x) = true := by simp [Nat.blt_eq, hpos]
  have h2 : Nat.beq (Nat.land forbid (Nat.shiftLeft 1 x)) 0 = true :=
    (land_shiftLeft_eq_zero_iff forbid x).2 hforb
  dsimp only
  rw [h1, h2]
  rfl

/-- Weighted popcount on 4 bits. -/
@[inline] def wt4 (w0 w1 w2 w3 x : ℕ) : ℕ :=
  (x % 2) * w0 + ((x / 2) % 2) * w1 + ((x / 4) % 2) * w2 + ((x / 8) % 2) * w3

/-- Weighted popcount on 5 bits. -/
@[inline] def wt5 (w0 w1 w2 w3 w4 x : ℕ) : ℕ :=
  wt4 w0 w1 w2 w3 x + ((x / 16) % 2) * w4

/-- Weighted popcount on 6 bits. -/
@[inline] def wt6 (w0 w1 w2 w3 w4 w5 x : ℕ) : ℕ :=
  wt5 w0 w1 w2 w3 w4 x + ((x / 32) % 2) * w5

/-- Weighted popcount on 7 bits. -/
@[inline] def wt7 (w0 w1 w2 w3 w4 w5 w6 x : ℕ) : ℕ :=
  wt6 w0 w1 w2 w3 w4 w5 x + ((x / 64) % 2) * w6

/-- Positive part of `wt x - thr`. -/
@[inline] def shPos (wt : ℕ → ℕ) (thr x : ℕ) : ℕ :=
  wt x - thr

/-- Negative part of `wt x - thr`. -/
@[inline] def shNeg (wt : ℕ → ℕ) (thr x : ℕ) : ℕ :=
  thr - wt x

theorem shPos_sub_shNeg (wt : ℕ → ℕ) (thr x : ℕ) :
    (shPos wt thr x : ℤ) - (shNeg wt thr x : ℤ) = (wt x : ℤ) - (thr : ℤ) := by
  unfold shPos shNeg; omega

theorem shPos_eq_zero_of_neg (wt : ℕ → ℕ) (thr x : ℕ)
    (h : (shPos wt thr x : ℤ) - (shNeg wt thr x : ℤ) < 0) : shPos wt thr x = 0 := by
  unfold shPos shNeg at h; unfold shPos; omega

/-- Helper: verify `∑ x ∈ B, (wt x - thr) ≥ tp - tn` from a `checkSSN ... = true` proof. -/
theorem sum_wt_sub_ge_of_checkSSN {A : List ℕ} {wt : ℕ → ℕ} {thr m : ℕ}
    {init : List ℕ} {forbid tp tn : ℕ} {ord : List ℕ}
    (hA_uc : ∀ a ∈ A, ∀ b ∈ A, Nat.lor a b ∈ A)
    (hord : ∀ x < 2 ^ m, x ∈ ord)
    (hchk : checkSSN A (shPos wt thr) (shNeg wt thr) init forbid tp tn
      (mkNegF (shNeg wt thr) forbid ord) = true)
    {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 2 ^ m) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (hBA : ∀ x ∈ B, ∀ a ∈ A, Nat.lor x a ∈ B)
    (hinit : ∀ x ∈ init, x ∈ B)
    (hforb : ∀ x ∈ B, forbid.testBit x = false) :
    (tp : ℤ) - (tn : ℤ) ≤ ∑ x ∈ B, ((wt x : ℤ) - (thr : ℤ)) := by
  have heq : ∑ x ∈ B, ((wt x : ℤ) - (thr : ℤ)) =
      ∑ x ∈ B, ((shPos wt thr x : ℤ) - (shNeg wt thr x : ℤ)) :=
    sum_congr rfl fun x _ => (shPos_sub_shNeg wt thr x).symm
  rw [heq]
  refine checkSSN_sound hA_uc hBne hBuc hBA hinit hforb ?_ hchk
  intro x hx hneg
  refine ⟨shPos_eq_zero_of_neg wt thr x hneg, mem_mkNegF (hord x (hBlt x hx)) ?_ (hforb x hx)⟩
  have := shPos_eq_zero_of_neg wt thr x hneg
  omega

/-- Helper to check that `forbid` built as a sum of `2 ^ y` avoids `B`. -/
theorem testBit_zero_of_notMem {y x : ℕ} (h : y ≠ x) : (2 ^ y).testBit x = false := by
  rw [Nat.testBit_two_pow]; simp [h]

theorem testBit_forb1 {a x : ℕ} (ha : x ≠ a) : (Nat.shiftLeft 1 a).testBit x = false := by
  change (1 <<< a).testBit x = false
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp [Ne.symm ha]

theorem testBit_forb3 {a b c x : ℕ} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    (Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 c))).testBit x =
      false := by
  have h1 : (1 <<< a).testBit x = false := testBit_forb1 ha
  have h2 : (1 <<< b).testBit x = false := testBit_forb1 hb
  have h3 : (1 <<< c).testBit x = false := testBit_forb1 hc
  change ((1 <<< a) ||| ((1 <<< b) ||| (1 <<< c))).testBit x = false
  rw [Nat.testBit_or, Nat.testBit_or, h1, h2, h3]
  rfl

theorem testBit_forb4 {a b c d x : ℕ} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (hd : x ≠ d) :
    (Nat.lor (Nat.shiftLeft 1 a)
      (Nat.lor (Nat.shiftLeft 1 b)
        (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 d)))).testBit x = false := by
  have h1 : (1 <<< a).testBit x = false := testBit_forb1 ha
  have h2 : (1 <<< b).testBit x = false := testBit_forb1 hb
  have h3 : (1 <<< c).testBit x = false := testBit_forb1 hc
  have h4 : (1 <<< d).testBit x = false := testBit_forb1 hd
  change ((1 <<< a) ||| ((1 <<< b) ||| ((1 <<< c) ||| (1 <<< d)))).testBit x = false
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h1, h2, h3, h4]
  rfl

/-- Close a family under a union-closed list `A` from closure under its generators. -/
theorem closed_with_list {B : Finset ℕ} {A : List ℕ}
    (h : ∀ a ∈ A, ∀ x ∈ B, Nat.lor x a ∈ B) :
    ∀ x ∈ B, ∀ a ∈ A, Nat.lor x a ∈ B := fun x hx a ha => h a ha x hx

theorem closed_with_lor {B : Finset ℕ} {a b : ℕ}
    (ha : ∀ x ∈ B, Nat.lor x a ∈ B) (hb : ∀ x ∈ B, Nat.lor x b ∈ B) :
    ∀ x ∈ B, Nat.lor x (Nat.lor a b) ∈ B := fun x hx => by
  rw [← lor_assoc_nat]; exact hb _ (ha x hx)

/-! ### Type 1: `K₃` (`{012, 013, 023}`, `m = 4`, `w = [1, 1, 1, 1]`) -/

def A_k3 : List ℕ := [7, 11, 13, 15]
def ord_k3 : List ℕ := [0, 1, 2, 4, 8, 3, 5, 6, 9, 10, 12, 7, 11, 13, 14, 15]
def wt_k3 (x : ℕ) : ℕ := wt4 1 1 1 1 x

private theorem huc_k3 : ∀ a ∈ A_k3, ∀ b ∈ A_k3, Nat.lor a b ∈ A_k3 := by decide
private theorem hord_k3 : ∀ x < 16, x ∈ ord_k3 := fun x hx => by
  have : ∀ i : Fin 16, i.val ∈ ord_k3 := by decide
  exact this ⟨x, hx⟩
private theorem cert_k3 :
    checkSSN A_k3 (shPos wt_k3 2) (shNeg wt_k3 2) [] 0 0 0
      (mkNegF (shNeg wt_k3 2) 0 ord_k3) = true := rfl

theorem k3_codes_nonneg {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 16) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h11 : ∀ x ∈ B, Nat.lor x 11 ∈ B)
    (h13 : ∀ x ∈ B, Nat.lor x 13 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_k3 x : ℤ) - 2) := by
  have hA : ∀ x ∈ B, ∀ a ∈ A_k3, Nat.lor x a ∈ B := by
    intro x hx a ha
    simp only [A_k3, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact h7 x hx
    · exact h11 x hx
    · exact h13 x hx
    · exact closed_with_lor h7 h11 x hx
  have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_k3 hord_k3 cert_k3 hBlt hBne hBuc hA
    (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

/-! ### Type 2: `K₁,₃` (`{012, 013, 014}`, `m = 5`, `w = [3, 3, 2, 2, 2]`) -/

def A_k13 : List ℕ := [7, 11, 15, 19, 23, 27, 31]
def ord_k13 : List ℕ :=
  [0, 4, 8, 16, 1, 2, 12, 20, 24, 5, 6, 9, 10, 17, 18, 3,
   28, 13, 14, 21, 22, 25, 26, 7, 11, 19, 29, 30, 15, 23, 27, 31]
def wt_k13 (x : ℕ) : ℕ := wt5 3 3 2 2 2 x

private theorem huc_k13 : ∀ a ∈ A_k13, ∀ b ∈ A_k13, Nat.lor a b ∈ A_k13 := by decide
private theorem hord_k13 : ∀ x < 32, x ∈ ord_k13 := fun x hx => by
  have : ∀ i : Fin 32, i.val ∈ ord_k13 := by decide
  exact this ⟨x, hx⟩
private theorem cert_k13 :
    checkSSN A_k13 (shPos wt_k13 6) (shNeg wt_k13 6) [] 0 0 0
      (mkNegF (shNeg wt_k13 6) 0 ord_k13) = true := rfl

theorem k13_codes_nonneg {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h11 : ∀ x ∈ B, Nat.lor x 11 ∈ B)
    (h19 : ∀ x ∈ B, Nat.lor x 19 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_k13 x : ℤ) - 6) := by
  have h15 := closed_with_lor h7 h11
  have hA : ∀ x ∈ B, ∀ a ∈ A_k13, Nat.lor x a ∈ B := by
    intro x hx a ha
    simp only [A_k13, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h7 x hx
    · exact h11 x hx
    · exact h15 x hx
    · exact h19 x hx
    · exact closed_with_lor h7 h19 x hx
    · exact closed_with_lor h11 h19 x hx
    · exact closed_with_lor h15 h19 x hx
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_k13 hord_k13 cert_k13 hBlt hBne hBuc hA
    (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

/-! ### Type 3: `P₄` (`{012, 023, 034}`, `m = 5`, `w = [4, 2, 3, 3, 2]`) -/

def A_p4 : List ℕ := [7, 13, 15, 25, 29, 31]
def ord_p4 : List ℕ :=
  [0, 2, 16, 4, 8, 1, 18, 6, 10, 20, 24, 3, 12, 17, 5, 9,
   22, 26, 14, 19, 28, 7, 11, 21, 25, 13, 30, 23, 27, 15, 29, 31]
def wt_p4 (x : ℕ) : ℕ := wt5 4 2 3 3 2 x

private theorem huc_p4 : ∀ a ∈ A_p4, ∀ b ∈ A_p4, Nat.lor a b ∈ A_p4 := by decide
private theorem hord_p4 : ∀ x < 32, x ∈ ord_p4 := fun x hx => by
  have : ∀ i : Fin 32, i.val ∈ ord_p4 := by decide
  exact this ⟨x, hx⟩
private theorem cert_p4 :
    checkSSN A_p4 (shPos wt_p4 7) (shNeg wt_p4 7) [] 0 0 0
      (mkNegF (shNeg wt_p4 7) 0 ord_p4) = true := rfl

theorem p4_codes_nonneg {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 32) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h13 : ∀ x ∈ B, Nat.lor x 13 ∈ B)
    (h25 : ∀ x ∈ B, Nat.lor x 25 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_p4 x : ℤ) - 7) := by
  have h15 := closed_with_lor h7 h13
  have hA : ∀ x ∈ B, ∀ a ∈ A_p4, Nat.lor x a ∈ B := by
    intro x hx a ha
    simp only [A_p4, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h7 x hx
    · exact h13 x hx
    · exact h15 x hx
    · exact h25 x hx
    · exact closed_with_lor h13 h25 x hx
    · exact closed_with_lor h15 h25 x hx
  have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_p4 hord_p4 cert_p4 hBlt hBne hBuc hA
    (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
  simpa using h

/-! ### Type 4: `P₃ + K₂` (`{012, 023, 045}`, `m = 6`, `w = [10, 5, 8, 5, 5, 5]`) -/

def A_p3k2_sl : List ℕ := [7, 13, 15]
def ord_p3k2_sl : List ℕ := [0, 2, 8, 4, 1, 10, 6, 12, 3, 9, 5, 14, 11, 7, 13, 15]
def wt_p3k2_sl (x : ℕ) : ℕ := wt4 10 5 8 5 x

def A_p3k2_H : List ℕ := [7, 13, 15, 17, 23, 29, 31]
def ord_p3k2_H : List ℕ :=
  [0, 2, 8, 4, 1, 10, 16, 6, 12, 3, 9, 18, 24, 5, 14, 20,
   11, 17, 26, 7, 13, 22, 28, 19, 25, 15, 21, 30, 27, 23, 29, 31]
def wt_p3k2_H (x : ℕ) : ℕ := wt5 10 5 8 5 10 x
def wt_p3k2 (x : ℕ) : ℕ := wt6 10 5 8 5 5 5 x

private theorem huc_p3k2_sl : ∀ a ∈ A_p3k2_sl, ∀ b ∈ A_p3k2_sl, Nat.lor a b ∈ A_p3k2_sl := by decide
private theorem hord_p3k2_sl : ∀ x < 16, x ∈ ord_p3k2_sl := fun x hx => by
  have : ∀ i : Fin 16, i.val ∈ ord_p3k2_sl := by decide
  exact this ⟨x, hx⟩
private theorem huc_p3k2_H : ∀ a ∈ A_p3k2_H, ∀ b ∈ A_p3k2_H, Nat.lor a b ∈ A_p3k2_H := by decide
private theorem hord_p3k2_H : ∀ x < 32, x ∈ ord_p3k2_H := fun x hx => by
  have : ∀ i : Fin 32, i.val ∈ ord_p3k2_H := by decide
  exact this ⟨x, hx⟩

private theorem cert_p3k2_sl_base :
    checkSSN A_p3k2_sl (shPos wt_p3k2_sl 14) (shNeg wt_p3k2_sl 14) [] 0 0 8
      (mkNegF (shNeg wt_p3k2_sl 14) 0 ord_p3k2_sl) = true := rfl
private theorem cert_p3k2_sl_no0 :
    checkSSN A_p3k2_sl (shPos wt_p3k2_sl 14) (shNeg wt_p3k2_sl 14) [] (Nat.shiftLeft 1 0) 0 0
      (mkNegF (shNeg wt_p3k2_sl 14) (Nat.shiftLeft 1 0) ord_p3k2_sl) = true := rfl
private theorem cert_p3k2_sl_in1 :
    checkSSN A_p3k2_sl (shPos wt_p3k2_sl 14) (shNeg wt_p3k2_sl 14) [1] 0 0 0
      (mkNegF (shNeg wt_p3k2_sl 14) 0 ord_p3k2_sl) = true := rfl
private theorem cert_p3k2_sl_no2 :
    checkSSN A_p3k2_sl (shPos wt_p3k2_sl 14) (shNeg wt_p3k2_sl 14) [] (Nat.shiftLeft 1 2) 0 0
      (mkNegF (shNeg wt_p3k2_sl 14) (Nat.shiftLeft 1 2) ord_p3k2_sl) = true := rfl
private theorem cert_p3k2_sl_no8 :
    checkSSN A_p3k2_sl (shPos wt_p3k2_sl 14) (shNeg wt_p3k2_sl 14) [] (Nat.shiftLeft 1 8) 0 0
      (mkNegF (shNeg wt_p3k2_sl 14) (Nat.shiftLeft 1 8) ord_p3k2_sl) = true := rfl
private theorem cert_p3k2_sl_no4 :
    checkSSN A_p3k2_sl (shPos wt_p3k2_sl 14) (shNeg wt_p3k2_sl 14) [] (Nat.shiftLeft 1 4) 0 4
      (mkNegF (shNeg wt_p3k2_sl 14) (Nat.shiftLeft 1 4) ord_p3k2_sl) = true := rfl
private theorem cert_p3k2_sl_in3 :
    checkSSN A_p3k2_sl (shPos wt_p3k2_sl 14) (shNeg wt_p3k2_sl 14) [3] 0 0 4
      (mkNegF (shNeg wt_p3k2_sl 14) 0 ord_p3k2_sl) = true := rfl
private theorem cert_p3k2_sl_in5 :
    checkSSN A_p3k2_sl (shPos wt_p3k2_sl 14) (shNeg wt_p3k2_sl 14) [5] 0 0 4
      (mkNegF (shNeg wt_p3k2_sl 14) 0 ord_p3k2_sl) = true := rfl
private theorem cert_p3k2_sl_in9 :
    checkSSN A_p3k2_sl (shPos wt_p3k2_sl 14) (shNeg wt_p3k2_sl 14) [9] 0 0 4
      (mkNegF (shNeg wt_p3k2_sl 14) 0 ord_p3k2_sl) = true := rfl

private theorem cert_p3k2_H0 :
    checkSSN A_p3k2_H (shPos wt_p3k2_H 19) (shNeg wt_p3k2_H 19) [] 0 0 0
      (mkNegF (shNeg wt_p3k2_H 19) 0 ord_p3k2_H) = true := rfl
private theorem cert_p3k2_H1 :
    checkSSN A_p3k2_H (shPos wt_p3k2_H 19) (shNeg wt_p3k2_H 19) [17] (Nat.shiftLeft 1 1) 8 0
      (mkNegF (shNeg wt_p3k2_H 19) (Nat.shiftLeft 1 1) ord_p3k2_H) = true := rfl
private def forb_p3k2_2 : ℕ :=
  Nat.lor (Nat.shiftLeft 1 1)
    (Nat.lor (Nat.shiftLeft 1 3) (Nat.lor (Nat.shiftLeft 1 5) (Nat.shiftLeft 1 9)))
private theorem cert_p3k2_H2 :
    checkSSN A_p3k2_H (shPos wt_p3k2_H 19) (shNeg wt_p3k2_H 19) [16, 18, 24, 17, 21]
      forb_p3k2_2 16 0
      (mkNegF (shNeg wt_p3k2_H 19) forb_p3k2_2 ord_p3k2_H) = true := rfl

private theorem p3k2_slice_props {S : Finset ℕ} (hSlt : ∀ y ∈ S, y < 16)
    (hSuc : ∀ a ∈ S, ∀ b ∈ S, Nat.lor a b ∈ S)
    (h7 : ∀ y ∈ S, Nat.lor y 7 ∈ S) (h13 : ∀ y ∈ S, Nat.lor y 13 ∈ S) :
    let sumS := ∑ y ∈ S, ((wt_p3k2_sl y : ℤ) - 14)
    (-8 ≤ sumS) ∧
    (sumS < 0 → 0 ∈ S ∧ 1 ∉ S ∧ 2 ∈ S ∧ 8 ∈ S) ∧
    (sumS < -4 → 4 ∈ S ∧ 3 ∉ S ∧ 5 ∉ S ∧ 9 ∉ S) := by
  intro sumS
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp [sumS]
  have hA : ∀ y ∈ S, ∀ a ∈ A_p3k2_sl, Nat.lor y a ∈ S := by
    intro y hy a ha
    simp only [A_p3k2_sl, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact h7 y hy
    · exact h13 y hy
    · exact closed_with_lor h7 h13 y hy
  have hge8 : -8 ≤ sumS := by
    have := sum_wt_sub_ge_of_checkSSN (m := 4) huc_p3k2_sl hord_p3k2_sl cert_p3k2_sl_base
      hSlt hSne hSuc hA (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
    simpa [sumS] using this
  have hlt0 : sumS < 0 → 0 ∈ S ∧ 1 ∉ S ∧ 2 ∈ S ∧ 8 ∈ S := by
    intro hlt
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hnot
      have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_p3k2_sl hord_p3k2_sl cert_p3k2_sl_no0
        hSlt hSne hSuc hA (fun _ h => by simp at h)
        (fun y hy => testBit_forb1 fun h => hnot (h ▸ hy))
      have h' : 0 ≤ sumS := by simpa [sumS] using h
      omega
    · intro h1
      have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_p3k2_sl hord_p3k2_sl cert_p3k2_sl_in1
        hSlt hSne hSuc hA (fun y hy => by simp at hy; rwa [hy]) (fun _ _ => Nat.zero_testBit _)
      have h' : 0 ≤ sumS := by simpa [sumS] using h
      omega
    · by_contra hnot
      have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_p3k2_sl hord_p3k2_sl cert_p3k2_sl_no2
        hSlt hSne hSuc hA (fun _ h => by simp at h)
        (fun y hy => testBit_forb1 fun h => hnot (h ▸ hy))
      have h' : 0 ≤ sumS := by simpa [sumS] using h
      omega
    · by_contra hnot
      have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_p3k2_sl hord_p3k2_sl cert_p3k2_sl_no8
        hSlt hSne hSuc hA (fun _ h => by simp at h)
        (fun y hy => testBit_forb1 fun h => hnot (h ▸ hy))
      have h' : 0 ≤ sumS := by simpa [sumS] using h
      omega
  have hlt4 : sumS < -4 → 4 ∈ S ∧ 3 ∉ S ∧ 5 ∉ S ∧ 9 ∉ S := by
    intro hlt
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hnot
      have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_p3k2_sl hord_p3k2_sl cert_p3k2_sl_no4
        hSlt hSne hSuc hA (fun _ h => by simp at h)
        (fun y hy => testBit_forb1 fun h => hnot (h ▸ hy))
      have h' : -4 ≤ sumS := by simpa [sumS] using h
      omega
    · intro h3
      have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_p3k2_sl hord_p3k2_sl cert_p3k2_sl_in3
        hSlt hSne hSuc hA (fun y hy => by simp at hy; rwa [hy]) (fun _ _ => Nat.zero_testBit _)
      have h' : -4 ≤ sumS := by simpa [sumS] using h
      omega
    · intro h5
      have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_p3k2_sl hord_p3k2_sl cert_p3k2_sl_in5
        hSlt hSne hSuc hA (fun y hy => by simp at hy; rwa [hy]) (fun _ _ => Nat.zero_testBit _)
      have h' : -4 ≤ sumS := by simpa [sumS] using h
      omega
    · intro h9
      have h := sum_wt_sub_ge_of_checkSSN (m := 4) huc_p3k2_sl hord_p3k2_sl cert_p3k2_sl_in9
        hSlt hSne hSuc hA (fun y hy => by simp at hy; rwa [hy]) (fun _ _ => Nat.zero_testBit _)
      have h' : -4 ≤ sumS := by simpa [sumS] using h
      omega
  exact ⟨hge8, hlt0, hlt4⟩

theorem p3k2_codes_nonneg {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 64) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h13 : ∀ x ∈ B, Nat.lor x 13 ∈ B)
    (h49 : ∀ x ∈ B, Nat.lor x 49 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_p3k2 x : ℤ) - 19) := by
  have hsplit := sum_pairCollapse (k := 4) hBlt
    (shFull := fun x => (wt_p3k2 x : ℤ) - 19)
    (shSlice := fun y => (wt_p3k2_sl y : ℤ) - 14)
    (shH := fun z => (wt_p3k2_H z : ℤ) - 19)
    (fun y hy => by simp only [wt_p3k2, wt_p3k2_H, wt6, wt5, wt4]; omega)
    (fun y hy => by simp only [wt_p3k2, wt_p3k2_sl, wt6, wt5, wt4]; omega)
    (fun y hy => by simp only [wt_p3k2, wt_p3k2_sl, wt6, wt5, wt4]; omega)
    (fun y hy => by simp only [wt_p3k2, wt_p3k2_H, wt6, wt5, wt4]; omega)
  rw [hsplit]
  set H := collapsed 4 B
  set S1 := part10 4 B
  set S2 := part01 4 B
  have hHlt : ∀ z ∈ H, z < 32 := fun z hz => collapsed_lt hz
  have hHne : H.Nonempty := collapsed_nonempty_of_hi (k := 4) (a₀ := 1) hBlt hBne (by omega) h49
  have hHuc : ∀ a ∈ H, ∀ b ∈ H, Nat.lor a b ∈ H := collapsed_lor_closed hBuc
  have hH7 : ∀ z ∈ H, Nat.lor z 7 ∈ H := collapsed_closed_with_lo (k := 4) (by omega) h7
  have hH13 : ∀ z ∈ H, Nat.lor z 13 ∈ H := collapsed_closed_with_lo (k := 4) (by omega) h13
  have hH17 : ∀ z ∈ H, Nat.lor z 17 ∈ H :=
    collapsed_closed_with_hi (k := 4) (a₀ := 1) (by omega) h49
  have hHA : ∀ z ∈ H, ∀ a ∈ A_p3k2_H, Nat.lor z a ∈ H := by
    intro z hz a ha
    have hH15 := closed_with_lor hH7 hH13
    simp only [A_p3k2_H, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hH7 z hz
    · exact hH13 z hz
    · exact hH15 z hz
    · exact hH17 z hz
    · exact closed_with_lor hH7 hH17 z hz
    · exact closed_with_lor hH13 hH17 z hz
    · exact closed_with_lor hH15 hH17 z hz
  obtain ⟨hs1_ge8, hs1_neg, hs1_lt4⟩ := p3k2_slice_props
    (fun y hy => part10_lt hy) (part10_lor_closed hBuc)
    (part10_closed_with (k := 4) (by omega) h7) (part10_closed_with (k := 4) (by omega) h13)
  obtain ⟨hs2_ge8, hs2_neg, hs2_lt4⟩ := p3k2_slice_props
    (fun y hy => part01_lt hy) (part01_lor_closed hBuc)
    (part01_closed_with (k := 4) (by omega) h7) (part01_closed_with (k := 4) (by omega) h13)
  set sumH := ∑ z ∈ H, ((wt_p3k2_H z : ℤ) - 19)
  set sum1 := ∑ y ∈ S1, ((wt_p3k2_sl y : ℤ) - 14)
  set sum2 := ∑ y ∈ S2, ((wt_p3k2_sl y : ℤ) - 14)
  have hH_ge8 : 17 ∈ H → 1 ∉ H → 8 ≤ sumH := fun h17 hn1 => by
    have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_p3k2_H hord_p3k2_H cert_p3k2_H1
      hHlt hHne hHuc hHA (fun z hz => by simp at hz; rwa [hz])
      (fun z hz => testBit_forb1 fun h => hn1 (h ▸ hz))
    simpa [sumH] using h
  have hH_ge16 : 16 ∈ H → 18 ∈ H → 24 ∈ H → 17 ∈ H → 21 ∈ H →
      1 ∉ H → 3 ∉ H → 5 ∉ H → 9 ∉ H → 16 ≤ sumH :=
    fun h16 h18 h24 h17 h21 hn1 hn3 hn5 hn9 => by
      have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_p3k2_H hord_p3k2_H cert_p3k2_H2
        hHlt hHne hHuc hHA
        (fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (fun z hz => testBit_forb4
          (fun h => hn1 (h ▸ hz)) (fun h => hn3 (h ▸ hz))
          (fun h => hn5 (h ▸ hz)) (fun h => hn9 (h ▸ hz)))
      simpa [sumH] using h
  by_cases h1 : sum1 < 0
  · obtain ⟨h1_0, h1_n1, h1_2, h1_8⟩ := hs1_neg h1
    have h17H : 17 ∈ H := mem_collapsed_of_part10_hi (k := 4) (a₀ := 1) (by omega) h49 h1_0
    have hn1H : 1 ∉ H := notMem_collapsed_of_zero_part10 hBuc h1_0 (by omega) h1_n1
    by_cases h2 : sum2 < 0
    · obtain ⟨h2_0, h2_n1, h2_2, h2_8⟩ := hs2_neg h2
      have h16H : 16 ∈ H := mem_collapsed_of_both hBuc h1_0 h2_0
      have h18H : 18 ∈ H := mem_collapsed_of_both hBuc h1_2 h2_2
      have h24H : 24 ∈ H := mem_collapsed_of_both hBuc h1_8 h2_8
      by_cases h1_4 : sum1 < -4
      · obtain ⟨h1_m4, h1_n3, h1_n5, h1_n9⟩ := hs1_lt4 h1_4
        have h21H : 21 ∈ H := mem_collapsed_of_part10_hi (k := 4) (a₀ := 1) (by omega) h49 h1_m4
        have := hH_ge16 h16H h18H h24H h17H h21H hn1H
          (notMem_collapsed_of_zero_part10 hBuc h1_0 (by omega) h1_n3)
          (notMem_collapsed_of_zero_part10 hBuc h1_0 (by omega) h1_n5)
          (notMem_collapsed_of_zero_part10 hBuc h1_0 (by omega) h1_n9)
        omega
      · by_cases h2_4 : sum2 < -4
        · obtain ⟨h2_m4, h2_n3, h2_n5, h2_n9⟩ := hs2_lt4 h2_4
          have h21H : 21 ∈ H := mem_collapsed_of_part01_hi (k := 4) (a₀ := 1) (by omega) h49 h2_m4
          have := hH_ge16 h16H h18H h24H h17H h21H hn1H
            (notMem_collapsed_of_zero_part01 hBuc h2_0 (by omega) h2_n3)
            (notMem_collapsed_of_zero_part01 hBuc h2_0 (by omega) h2_n5)
            (notMem_collapsed_of_zero_part01 hBuc h2_0 (by omega) h2_n9)
          omega
        · have := hH_ge8 h17H hn1H; omega
    · have := hH_ge8 h17H hn1H; omega
  · by_cases h2 : sum2 < 0
    · obtain ⟨h2_0, h2_n1, _, _⟩ := hs2_neg h2
      have := hH_ge8
        (mem_collapsed_of_part01_hi (k := 4) (a₀ := 1) (by omega) h49 h2_0)
        (notMem_collapsed_of_zero_part01 hBuc h2_0 (by omega) h2_n1)
      omega
    · have hH0 : 0 ≤ sumH := by
        have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_p3k2_H hord_p3k2_H cert_p3k2_H0
          hHlt hHne hHuc hHA (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
        simpa [sumH] using h
      omega

/-! ### Type 5: `3K₂` (`{012, 034, 056}`, `m = 7`, `w = [2, 1, 1, 1, 1, 1, 1]`) -/

def A_3k2_sl : List ℕ := [7, 25, 31]
def ord_3k2_sl : List ℕ :=
  [0, 2, 4, 8, 16, 1, 6, 10, 12, 18, 20, 24, 3, 5, 9, 14,
   17, 22, 26, 28, 7, 11, 13, 19, 21, 25, 30, 15, 23, 27, 29, 31]
def wt_3k2_sl (x : ℕ) : ℕ := wt5 2 1 1 1 1 x

def A_3k2_H3 : List ℕ := [7, 9, 15]
def ord_3k2_H3 : List ℕ := [0, 2, 4, 1, 6, 8, 3, 5, 10, 12, 7, 9, 14, 11, 13, 15]
def wt_3k2_H3 (x : ℕ) : ℕ := wt4 2 1 1 2 x

def A_3k2_K : List ℕ := [7, 9, 15, 17, 23, 25, 31]
def ord_3k2_K : List ℕ :=
  [0, 2, 4, 1, 6, 8, 16, 3, 5, 10, 12, 18, 20, 7, 9, 14,
   17, 22, 24, 11, 13, 19, 21, 26, 28, 15, 23, 25, 30, 27, 29, 31]
def wt_3k2_K (x : ℕ) : ℕ := wt5 2 1 1 2 2 x

def wt_3k2_H (x : ℕ) : ℕ := wt6 2 1 1 1 1 2 x
def wt_3k2_Hr (x : ℕ) : ℕ := wt6 2 1 1 2 1 1 x
def wt_3k2 (x : ℕ) : ℕ := wt7 2 1 1 1 1 1 1 x

private theorem huc_3k2_sl : ∀ a ∈ A_3k2_sl, ∀ b ∈ A_3k2_sl, Nat.lor a b ∈ A_3k2_sl := by decide
private theorem hord_3k2_sl : ∀ x < 32, x ∈ ord_3k2_sl := fun x hx => by
  have : ∀ i : Fin 32, i.val ∈ ord_3k2_sl := by decide
  exact this ⟨x, hx⟩
private theorem huc_3k2_H3 : ∀ a ∈ A_3k2_H3, ∀ b ∈ A_3k2_H3, Nat.lor a b ∈ A_3k2_H3 := by decide
private theorem hord_3k2_H3 : ∀ x < 16, x ∈ ord_3k2_H3 := fun x hx => by
  have : ∀ i : Fin 16, i.val ∈ ord_3k2_H3 := by decide
  exact this ⟨x, hx⟩
private theorem huc_3k2_K : ∀ a ∈ A_3k2_K, ∀ b ∈ A_3k2_K, Nat.lor a b ∈ A_3k2_K := by decide
private theorem hord_3k2_K : ∀ x < 32, x ∈ ord_3k2_K := fun x hx => by
  have : ∀ i : Fin 32, i.val ∈ ord_3k2_K := by decide
  exact this ⟨x, hx⟩

private theorem cert_3k2_sl_base :
    checkSSN A_3k2_sl (shPos wt_3k2_sl 3) (shNeg wt_3k2_sl 3) [] 0 0 3
      (mkNegF (shNeg wt_3k2_sl 3) 0 ord_3k2_sl) = true := rfl
private theorem cert_3k2_sl_no0 :
    checkSSN A_3k2_sl (shPos wt_3k2_sl 3) (shNeg wt_3k2_sl 3) [] (Nat.shiftLeft 1 0) 0 0
      (mkNegF (shNeg wt_3k2_sl 3) (Nat.shiftLeft 1 0) ord_3k2_sl) = true := rfl
private theorem cert_3k2_sl_in1 :
    checkSSN A_3k2_sl (shPos wt_3k2_sl 3) (shNeg wt_3k2_sl 3) [1] 0 0 0
      (mkNegF (shNeg wt_3k2_sl 3) 0 ord_3k2_sl) = true := rfl
private theorem cert_3k2_sl_no2 :
    checkSSN A_3k2_sl (shPos wt_3k2_sl 3) (shNeg wt_3k2_sl 3) [] (Nat.shiftLeft 1 2) 0 1
      (mkNegF (shNeg wt_3k2_sl 3) (Nat.shiftLeft 1 2) ord_3k2_sl) = true := rfl
private theorem cert_3k2_sl_no4 :
    checkSSN A_3k2_sl (shPos wt_3k2_sl 3) (shNeg wt_3k2_sl 3) [] (Nat.shiftLeft 1 4) 0 1
      (mkNegF (shNeg wt_3k2_sl 3) (Nat.shiftLeft 1 4) ord_3k2_sl) = true := rfl
private theorem cert_3k2_sl_no8 :
    checkSSN A_3k2_sl (shPos wt_3k2_sl 3) (shNeg wt_3k2_sl 3) [] (Nat.shiftLeft 1 8) 0 1
      (mkNegF (shNeg wt_3k2_sl 3) (Nat.shiftLeft 1 8) ord_3k2_sl) = true := rfl
private theorem cert_3k2_sl_no16 :
    checkSSN A_3k2_sl (shPos wt_3k2_sl 3) (shNeg wt_3k2_sl 3) [] (Nat.shiftLeft 1 16) 0 1
      (mkNegF (shNeg wt_3k2_sl 3) (Nat.shiftLeft 1 16) ord_3k2_sl) = true := rfl
private theorem cert_3k2_sl_in3 :
    checkSSN A_3k2_sl (shPos wt_3k2_sl 3) (shNeg wt_3k2_sl 3) [3] 0 0 1
      (mkNegF (shNeg wt_3k2_sl 3) 0 ord_3k2_sl) = true := rfl
private theorem cert_3k2_sl_in5 :
    checkSSN A_3k2_sl (shPos wt_3k2_sl 3) (shNeg wt_3k2_sl 3) [5] 0 0 1
      (mkNegF (shNeg wt_3k2_sl 3) 0 ord_3k2_sl) = true := rfl
private theorem cert_3k2_sl_in9 :
    checkSSN A_3k2_sl (shPos wt_3k2_sl 3) (shNeg wt_3k2_sl 3) [9] 0 0 1
      (mkNegF (shNeg wt_3k2_sl 3) 0 ord_3k2_sl) = true := rfl
private theorem cert_3k2_sl_in17 :
    checkSSN A_3k2_sl (shPos wt_3k2_sl 3) (shNeg wt_3k2_sl 3) [17] 0 0 1
      (mkNegF (shNeg wt_3k2_sl 3) 0 ord_3k2_sl) = true := rfl

private theorem cert_3k2_H3_0 :
    checkSSN A_3k2_H3 (shPos wt_3k2_H3 3) (shNeg wt_3k2_H3 3) [] 0 0 0
      (mkNegF (shNeg wt_3k2_H3 3) 0 ord_3k2_H3) = true := rfl
private theorem cert_3k2_H3_1 :
    checkSSN A_3k2_H3 (shPos wt_3k2_H3 3) (shNeg wt_3k2_H3 3) [9] (Nat.shiftLeft 1 1) 1 0
      (mkNegF (shNeg wt_3k2_H3 3) (Nat.shiftLeft 1 1) ord_3k2_H3) = true := rfl

private theorem cert_3k2_K0 :
    checkSSN A_3k2_K (shPos wt_3k2_K 4) (shNeg wt_3k2_K 4) [] 0 0 0
      (mkNegF (shNeg wt_3k2_K 4) 0 ord_3k2_K) = true := rfl
private theorem cert_3k2_K1 :
    checkSSN A_3k2_K (shPos wt_3k2_K 4) (shNeg wt_3k2_K 4) [9] (Nat.shiftLeft 1 1) 2 0
      (mkNegF (shNeg wt_3k2_K 4) (Nat.shiftLeft 1 1) ord_3k2_K) = true := rfl
private def forb_3k2_K2 : ℕ :=
  Nat.lor (Nat.shiftLeft 1 1) (Nat.lor (Nat.shiftLeft 1 3) (Nat.shiftLeft 1 5))
private theorem cert_3k2_K2 :
    checkSSN A_3k2_K (shPos wt_3k2_K 4) (shNeg wt_3k2_K 4) [9, 11, 13, 25] forb_3k2_K2 4 0
      (mkNegF (shNeg wt_3k2_K 4) forb_3k2_K2 ord_3k2_K) = true := rfl

private theorem threeK2_slice_props {S : Finset ℕ} (hSlt : ∀ y ∈ S, y < 32)
    (hSuc : ∀ a ∈ S, ∀ b ∈ S, Nat.lor a b ∈ S)
    (h7 : ∀ y ∈ S, Nat.lor y 7 ∈ S) (h25 : ∀ y ∈ S, Nat.lor y 25 ∈ S) :
    let sumS := ∑ y ∈ S, ((wt_3k2_sl y : ℤ) - 3)
    (-3 ≤ sumS) ∧
    (sumS < 0 → 0 ∈ S ∧ 1 ∉ S) ∧
    (sumS < -1 → 2 ∈ S ∧ 4 ∈ S ∧ 8 ∈ S ∧ 16 ∈ S ∧ 3 ∉ S ∧ 5 ∉ S ∧ 9 ∉ S ∧ 17 ∉ S) := by
  intro sumS
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp [sumS]
  have hA : ∀ y ∈ S, ∀ a ∈ A_3k2_sl, Nat.lor y a ∈ S := by
    intro y hy a ha
    simp only [A_3k2_sl, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact h7 y hy
    · exact h25 y hy
    · exact closed_with_lor h7 h25 y hy
  have hge3 : -3 ≤ sumS := by
    have := sum_wt_sub_ge_of_checkSSN (m := 5) huc_3k2_sl hord_3k2_sl cert_3k2_sl_base
      hSlt hSne hSuc hA (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
    simpa [sumS] using this
  have hlt0 : sumS < 0 → 0 ∈ S ∧ 1 ∉ S := by
    intro hlt
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_3k2_sl hord_3k2_sl cert_3k2_sl_no0
        hSlt hSne hSuc hA (fun _ h => by simp at h)
        (fun y hy => testBit_forb1 fun h => hnot (h ▸ hy))
      have h' : 0 ≤ sumS := by simpa [sumS] using h
      omega
    · intro h1
      have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_3k2_sl hord_3k2_sl cert_3k2_sl_in1
        hSlt hSne hSuc hA (fun y hy => by simp at hy; rwa [hy]) (fun _ _ => Nat.zero_testBit _)
      have h' : 0 ≤ sumS := by simpa [sumS] using h
      omega
  have hlt1 : sumS < -1 → 2 ∈ S ∧ 4 ∈ S ∧ 8 ∈ S ∧ 16 ∈ S ∧ 3 ∉ S ∧ 5 ∉ S ∧ 9 ∉ S ∧ 17 ∉ S := by
    intro hlt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hnot
      have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_3k2_sl hord_3k2_sl cert_3k2_sl_no2
        hSlt hSne hSuc hA (fun _ h => by simp at h)
        (fun y hy => testBit_forb1 fun h => hnot (h ▸ hy))
      have h' : -1 ≤ sumS := by simpa [sumS] using h
      omega
    · by_contra hnot
      have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_3k2_sl hord_3k2_sl cert_3k2_sl_no4
        hSlt hSne hSuc hA (fun _ h => by simp at h)
        (fun y hy => testBit_forb1 fun h => hnot (h ▸ hy))
      have h' : -1 ≤ sumS := by simpa [sumS] using h
      omega
    · by_contra hnot
      have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_3k2_sl hord_3k2_sl cert_3k2_sl_no8
        hSlt hSne hSuc hA (fun _ h => by simp at h)
        (fun y hy => testBit_forb1 fun h => hnot (h ▸ hy))
      have h' : -1 ≤ sumS := by simpa [sumS] using h
      omega
    · by_contra hnot
      have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_3k2_sl hord_3k2_sl cert_3k2_sl_no16
        hSlt hSne hSuc hA (fun _ h => by simp at h)
        (fun y hy => testBit_forb1 fun h => hnot (h ▸ hy))
      have h' : -1 ≤ sumS := by simpa [sumS] using h
      omega
    · intro h3
      have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_3k2_sl hord_3k2_sl cert_3k2_sl_in3
        hSlt hSne hSuc hA (fun y hy => by simp at hy; rwa [hy]) (fun _ _ => Nat.zero_testBit _)
      have h' : -1 ≤ sumS := by simpa [sumS] using h
      omega
    · intro h5
      have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_3k2_sl hord_3k2_sl cert_3k2_sl_in5
        hSlt hSne hSuc hA (fun y hy => by simp at hy; rwa [hy]) (fun _ _ => Nat.zero_testBit _)
      have h' : -1 ≤ sumS := by simpa [sumS] using h
      omega
    · intro h9
      have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_3k2_sl hord_3k2_sl cert_3k2_sl_in9
        hSlt hSne hSuc hA (fun y hy => by simp at hy; rwa [hy]) (fun _ _ => Nat.zero_testBit _)
      have h' : -1 ≤ sumS := by simpa [sumS] using h
      omega
    · intro h17
      have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_3k2_sl hord_3k2_sl cert_3k2_sl_in17
        hSlt hSne hSuc hA (fun y hy => by simp at hy; rwa [hy]) (fun _ _ => Nat.zero_testBit _)
      have h' : -1 ≤ sumS := by simpa [sumS] using h
      omega
  exact ⟨hge3, hlt0, hlt1⟩

private theorem threeK2_H_bounds {H : Finset ℕ} (hHlt : ∀ z ∈ H, z < 64) (hHne : H.Nonempty)
    (hHuc : ∀ a ∈ H, ∀ b ∈ H, Nat.lor a b ∈ H)
    (h7 : ∀ z ∈ H, Nat.lor z 7 ∈ H) (h25 : ∀ z ∈ H, Nat.lor z 25 ∈ H)
    (h33 : ∀ z ∈ H, Nat.lor z 33 ∈ H) :
    let sumH := ∑ z ∈ H, ((wt_3k2_H z : ℤ) - 4)
    (0 ≤ sumH) ∧
    (33 ∈ H → 1 ∉ H → 2 ≤ sumH) ∧
    (33 ∈ H → 35 ∈ H → 37 ∈ H → 41 ∈ H → 49 ∈ H →
      1 ∉ H → 3 ∉ H → 5 ∉ H → 9 ∉ H → 17 ∉ H → 6 ≤ sumH) := by
  intro sumH
  set Hr := H.image rotTop3
  have hwt_rot : ∀ z < 64, wt_3k2_Hr (rotTop3 z) = wt_3k2_H z := fun z hz => by
    have : ∀ i : Fin 64, wt_3k2_Hr (rotTop3 i.val) = wt_3k2_H i.val := by decide
    exact this ⟨z, hz⟩
  have hsum_rot : sumH = ∑ w ∈ Hr, ((wt_3k2_Hr w : ℤ) - 4) := by
    unfold sumH Hr
    rw [sum_image fun a ha b hb hab => rotTop3_inj (hHlt a ha) (hHlt b hb) hab]
    exact sum_congr rfl fun z hz => by rw [hwt_rot z (hHlt z hz)]
  have hHrlt : ∀ w ∈ Hr, w < 64 := fun w hw => by
    obtain ⟨z, -, rfl⟩ := mem_image.1 hw; exact rotTop3_lt
  have hHrne : Hr.Nonempty := hHne.image _
  have hHruc : ∀ a ∈ Hr, ∀ b ∈ Hr, Nat.lor a b ∈ Hr := by
    intro a ha b hb
    obtain ⟨z1, hz1, rfl⟩ := mem_image.1 ha
    obtain ⟨z2, hz2, rfl⟩ := mem_image.1 hb
    rw [← rotTop3_lor]
    exact mem_image_of_mem _ (hHuc z1 hz1 z2 hz2)
  have hHr_mem : ∀ z < 64, rotTop3 z ∈ Hr ↔ z ∈ H := fun z hz => by
    simp only [Hr, mem_image]
    exact ⟨fun ⟨u, hu, heq⟩ => by rwa [← rotTop3_inj (hHlt u hu) hz heq], fun h => ⟨z, h, rfl⟩⟩
  have hHr7 : ∀ w ∈ Hr, Nat.lor w 7 ∈ Hr := by
    intro w hw; obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
    have : rotTop3 7 = 7 := rfl
    rw [← this, ← rotTop3_lor]; exact mem_image_of_mem _ (h7 z hz)
  have hHr9 : ∀ w ∈ Hr, Nat.lor w 9 ∈ Hr := by
    intro w hw; obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
    have : rotTop3 33 = 9 := rfl
    rw [← this, ← rotTop3_lor]; exact mem_image_of_mem _ (h33 z hz)
  have hHr49 : ∀ w ∈ Hr, Nat.lor w 49 ∈ Hr := by
    intro w hw; obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
    have : rotTop3 25 = 49 := rfl
    rw [← this, ← rotTop3_lor]; exact mem_image_of_mem _ (h25 z hz)
  have hsplit := sum_pairCollapse (k := 4) hHrlt
    (shFull := fun w => (wt_3k2_Hr w : ℤ) - 4)
    (shSlice := fun y => (wt_3k2_H3 y : ℤ) - 3)
    (shH := fun u => (wt_3k2_K u : ℤ) - 4)
    (fun y hy => by simp only [wt_3k2_Hr, wt_3k2_K, wt6, wt5, wt4]; omega)
    (fun y hy => by simp only [wt_3k2_Hr, wt_3k2_H3, wt6, wt5, wt4]; omega)
    (fun y hy => by simp only [wt_3k2_Hr, wt_3k2_H3, wt6, wt5, wt4]; omega)
    (fun y hy => by simp only [wt_3k2_Hr, wt_3k2_K, wt6, wt5, wt4]; omega)
  set K := collapsed 4 Hr
  set H3 := part10 4 Hr
  set H4 := part01 4 Hr
  have hKlt : ∀ u ∈ K, u < 32 := fun u hu => collapsed_lt hu
  have hKne : K.Nonempty := collapsed_nonempty_of_hi (k := 4) (a₀ := 1) hHrlt hHrne (by omega) hHr49
  have hKuc : ∀ a ∈ K, ∀ b ∈ K, Nat.lor a b ∈ K := collapsed_lor_closed hHruc
  have hK7 := collapsed_closed_with_lo (k := 4) (by omega) hHr7
  have hK9 := collapsed_closed_with_lo (k := 4) (by omega) hHr9
  have hK17 := collapsed_closed_with_hi (k := 4) (a₀ := 1) (by omega) hHr49
  have hKA : ∀ u ∈ K, ∀ a ∈ A_3k2_K, Nat.lor u a ∈ K := by
    intro u hu a ha
    have hK15 := closed_with_lor hK7 hK9
    simp only [A_3k2_K, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hK7 u hu
    · exact hK9 u hu
    · exact hK15 u hu
    · exact hK17 u hu
    · exact closed_with_lor hK7 hK17 u hu
    · exact closed_with_lor hK9 hK17 u hu
    · exact closed_with_lor hK15 hK17 u hu
  have hH3_nonneg : ∀ S : Finset ℕ, (∀ y ∈ S, y < 16) →
      (∀ a ∈ S, ∀ b ∈ S, Nat.lor a b ∈ S) →
      (∀ y ∈ S, Nat.lor y 7 ∈ S) → (∀ y ∈ S, Nat.lor y 9 ∈ S) →
      0 ≤ ∑ y ∈ S, ((wt_3k2_H3 y : ℤ) - 3) := by
    intro S hSlt hSuc hs7 hs9
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    have hsA : ∀ y ∈ S, ∀ a ∈ A_3k2_H3, Nat.lor y a ∈ S := by
      intro y hy a ha
      simp only [A_3k2_H3, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hs7 y hy
      · exact hs9 y hy
      · exact closed_with_lor hs7 hs9 y hy
    have := sum_wt_sub_ge_of_checkSSN (m := 4) huc_3k2_H3 hord_3k2_H3 cert_3k2_H3_0
      hSlt hSne hSuc hsA (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
    simpa using this
  have hH3_ge1 : ∀ S : Finset ℕ, (∀ y ∈ S, y < 16) →
      (∀ a ∈ S, ∀ b ∈ S, Nat.lor a b ∈ S) →
      (∀ y ∈ S, Nat.lor y 7 ∈ S) → (∀ y ∈ S, Nat.lor y 9 ∈ S) →
      9 ∈ S → 1 ∉ S → 1 ≤ ∑ y ∈ S, ((wt_3k2_H3 y : ℤ) - 3) := by
    intro S hSlt hSuc hs7 hs9 h9S hn1S
    have hsA : ∀ y ∈ S, ∀ a ∈ A_3k2_H3, Nat.lor y a ∈ S := by
      intro y hy a ha
      simp only [A_3k2_H3, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hs7 y hy
      · exact hs9 y hy
      · exact closed_with_lor hs7 hs9 y hy
    have := sum_wt_sub_ge_of_checkSSN (m := 4) huc_3k2_H3 hord_3k2_H3 cert_3k2_H3_1
      hSlt ⟨9, h9S⟩ hSuc hsA (fun y hy => by simp at hy; rwa [hy])
      (fun y hy => testBit_forb1 fun h => hn1S (h ▸ hy))
    simpa using this
  have hH3_0 := hH3_nonneg H3 (fun y hy => part10_lt hy) (part10_lor_closed hHruc)
    (part10_closed_with (k := 4) (by omega) hHr7) (part10_closed_with (k := 4) (by omega) hHr9)
  have hH4_0 := hH3_nonneg H4 (fun y hy => part01_lt hy) (part01_lor_closed hHruc)
    (part01_closed_with (k := 4) (by omega) hHr7) (part01_closed_with (k := 4) (by omega) hHr9)
  rw [hsum_rot, hsplit]
  refine ⟨?_, ?_, ?_⟩
  · have hK0' : 0 ≤ ∑ u ∈ K, ((wt_3k2_K u : ℤ) - 4) := by
      have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_3k2_K hord_3k2_K cert_3k2_K0
        hKlt hKne hKuc hKA (fun _ h => by simp at h) (fun _ _ => Nat.zero_testBit _)
      simpa using h
    linarith
  · intro h33H hn1H
    have h9K : 9 ∈ K := (mem_collapsed_lo (k := 4) (by omega)).2
      ((hHr_mem 33 (by omega)).2 h33H)
    have hn1K : 1 ∉ K := fun h =>
      hn1H ((hHr_mem 1 (by omega)).1 ((mem_collapsed_lo (k := 4) (y := 1) (by omega)).1 h))
    have hK2' : 2 ≤ ∑ u ∈ K, ((wt_3k2_K u : ℤ) - 4) := by
      have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_3k2_K hord_3k2_K cert_3k2_K1
        hKlt hKne hKuc hKA (fun u hu => by simp at hu; rwa [hu])
        (fun u hu => testBit_forb1 fun h => hn1K (h ▸ hu))
      simpa using h
    linarith
  · intro h33H h35H h37H h41H h49H hn1H hn3H hn5H hn9H hn17H
    have h9K : 9 ∈ K := (mem_collapsed_lo (k := 4) (by omega)).2
      ((hHr_mem 33 (by omega)).2 h33H)
    have h11K : 11 ∈ K := (mem_collapsed_lo (k := 4) (by omega)).2
      ((hHr_mem 35 (by omega)).2 h35H)
    have h13K : 13 ∈ K := (mem_collapsed_lo (k := 4) (by omega)).2
      ((hHr_mem 37 (by omega)).2 h37H)
    have h9H3 : 9 ∈ H3 := mem_part10.2 ⟨by omega, (hHr_mem 41 (by omega)).2 h41H⟩
    have h9H4 : 9 ∈ H4 := mem_part01.2 ⟨by omega, (hHr_mem 49 (by omega)).2 h49H⟩
    have h25K : 25 ∈ K := mem_collapsed_of_both hHruc h9H3 h9H4
    have hn1K : 1 ∉ K := fun h =>
      hn1H ((hHr_mem 1 (by omega)).1 ((mem_collapsed_lo (k := 4) (y := 1) (by omega)).1 h))
    have hn3K : 3 ∉ K := fun h =>
      hn3H ((hHr_mem 3 (by omega)).1 ((mem_collapsed_lo (k := 4) (y := 3) (by omega)).1 h))
    have hn5K : 5 ∉ K := fun h =>
      hn5H ((hHr_mem 5 (by omega)).1 ((mem_collapsed_lo (k := 4) (y := 5) (by omega)).1 h))
    have hn1H3 : 1 ∉ H3 := fun h =>
      hn9H ((hHr_mem 9 (by omega)).1 (mem_part10.1 h).2)
    have hn1H4 : 1 ∉ H4 := fun h =>
      hn17H ((hHr_mem 17 (by omega)).1 (mem_part01.1 h).2)
    have hH3_1 := hH3_ge1 H3 (fun y hy => part10_lt hy) (part10_lor_closed hHruc)
      (part10_closed_with (k := 4) (by omega) hHr7)
      (part10_closed_with (k := 4) (by omega) hHr9) h9H3 hn1H3
    have hH4_1 := hH3_ge1 H4 (fun y hy => part01_lt hy) (part01_lor_closed hHruc)
      (part01_closed_with (k := 4) (by omega) hHr7)
      (part01_closed_with (k := 4) (by omega) hHr9) h9H4 hn1H4
    have hK4' : 4 ≤ ∑ u ∈ K, ((wt_3k2_K u : ℤ) - 4) := by
      have h := sum_wt_sub_ge_of_checkSSN (m := 5) huc_3k2_K hord_3k2_K cert_3k2_K2
        hKlt hKne hKuc hKA
        (fun u hu => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> assumption)
        (fun u hu => testBit_forb3
          (fun h => hn1K (h ▸ hu)) (fun h => hn3K (h ▸ hu)) (fun h => hn5K (h ▸ hu)))
      simpa using h
    linarith

theorem threeK2_codes_nonneg {B : Finset ℕ} (hBlt : ∀ x ∈ B, x < 128) (hBne : B.Nonempty)
    (hBuc : ∀ a ∈ B, ∀ b ∈ B, Nat.lor a b ∈ B)
    (h7 : ∀ x ∈ B, Nat.lor x 7 ∈ B) (h25 : ∀ x ∈ B, Nat.lor x 25 ∈ B)
    (h97 : ∀ x ∈ B, Nat.lor x 97 ∈ B) :
    0 ≤ ∑ x ∈ B, ((wt_3k2 x : ℤ) - 4) := by
  have hsplit := sum_pairCollapse (k := 5) hBlt
    (shFull := fun x => (wt_3k2 x : ℤ) - 4)
    (shSlice := fun y => (wt_3k2_sl y : ℤ) - 3)
    (shH := fun z => (wt_3k2_H z : ℤ) - 4)
    (fun y hy => by simp only [wt_3k2, wt_3k2_H, wt7, wt6, wt5, wt4]; omega)
    (fun y hy => by simp only [wt_3k2, wt_3k2_sl, wt7, wt6, wt5, wt4]; omega)
    (fun y hy => by simp only [wt_3k2, wt_3k2_sl, wt7, wt6, wt5, wt4]; omega)
    (fun y hy => by simp only [wt_3k2, wt_3k2_H, wt7, wt6, wt5, wt4]; omega)
  rw [hsplit]
  set H := collapsed 5 B
  set S1 := part10 5 B
  set S2 := part01 5 B
  obtain ⟨hH0, hH2, hH6⟩ := threeK2_H_bounds
    (fun z hz => collapsed_lt hz)
    (collapsed_nonempty_of_hi (k := 5) (a₀ := 1) hBlt hBne (by omega) h97)
    (collapsed_lor_closed hBuc)
    (collapsed_closed_with_lo (k := 5) (by omega) h7)
    (collapsed_closed_with_lo (k := 5) (by omega) h25)
    (collapsed_closed_with_hi (k := 5) (a₀ := 1) (by omega) h97)
  obtain ⟨hs1_ge3, hs1_neg, hs1_lt1⟩ := threeK2_slice_props
    (fun y hy => part10_lt hy) (part10_lor_closed hBuc)
    (part10_closed_with (k := 5) (by omega) h7) (part10_closed_with (k := 5) (by omega) h25)
  obtain ⟨hs2_ge3, hs2_neg, hs2_lt1⟩ := threeK2_slice_props
    (fun y hy => part01_lt hy) (part01_lor_closed hBuc)
    (part01_closed_with (k := 5) (by omega) h7) (part01_closed_with (k := 5) (by omega) h25)
  set sumH := ∑ z ∈ H, ((wt_3k2_H z : ℤ) - 4)
  set sum1 := ∑ y ∈ S1, ((wt_3k2_sl y : ℤ) - 3)
  set sum2 := ∑ y ∈ S2, ((wt_3k2_sl y : ℤ) - 3)
  by_cases h1 : sum1 < -1
  · obtain ⟨h0, hn1⟩ := hs1_neg (by omega)
    obtain ⟨h2, h4, h8, h16, hn3, hn5, hn9, hn17⟩ := hs1_lt1 h1
    have h6 := hH6
      (mem_collapsed_of_part10_hi (k := 5) (a₀ := 1) (by omega) h97 h0)
      (mem_collapsed_of_part10_hi (k := 5) (a₀ := 1) (by omega) h97 h2)
      (mem_collapsed_of_part10_hi (k := 5) (a₀ := 1) (by omega) h97 h4)
      (mem_collapsed_of_part10_hi (k := 5) (a₀ := 1) (by omega) h97 h8)
      (mem_collapsed_of_part10_hi (k := 5) (a₀ := 1) (by omega) h97 h16)
      (notMem_collapsed_of_zero_part10 hBuc h0 (by omega) hn1)
      (notMem_collapsed_of_zero_part10 hBuc h0 (by omega) hn3)
      (notMem_collapsed_of_zero_part10 hBuc h0 (by omega) hn5)
      (notMem_collapsed_of_zero_part10 hBuc h0 (by omega) hn9)
      (notMem_collapsed_of_zero_part10 hBuc h0 (by omega) hn17)
    omega
  · by_cases h2 : sum2 < -1
    · obtain ⟨h0, hn1⟩ := hs2_neg (by omega)
      obtain ⟨h2', h4, h8, h16, hn3, hn5, hn9, hn17⟩ := hs2_lt1 h2
      have h6 := hH6
        (mem_collapsed_of_part01_hi (k := 5) (a₀ := 1) (by omega) h97 h0)
        (mem_collapsed_of_part01_hi (k := 5) (a₀ := 1) (by omega) h97 h2')
        (mem_collapsed_of_part01_hi (k := 5) (a₀ := 1) (by omega) h97 h4)
        (mem_collapsed_of_part01_hi (k := 5) (a₀ := 1) (by omega) h97 h8)
        (mem_collapsed_of_part01_hi (k := 5) (a₀ := 1) (by omega) h97 h16)
        (notMem_collapsed_of_zero_part01 hBuc h0 (by omega) hn1)
        (notMem_collapsed_of_zero_part01 hBuc h0 (by omega) hn3)
        (notMem_collapsed_of_zero_part01 hBuc h0 (by omega) hn5)
        (notMem_collapsed_of_zero_part01 hBuc h0 (by omega) hn9)
        (notMem_collapsed_of_zero_part01 hBuc h0 (by omega) hn17)
      omega
    · by_cases h1n : sum1 < 0
      · obtain ⟨h0, hn1⟩ := hs1_neg h1n
        have := hH2 (mem_collapsed_of_part10_hi (k := 5) (a₀ := 1) (by omega) h97 h0)
          (notMem_collapsed_of_zero_part10 hBuc h0 (by omega) hn1)
        omega
      · by_cases h2n : sum2 < 0
        · obtain ⟨h0, hn1⟩ := hs2_neg h2n
          have := hH2 (mem_collapsed_of_part01_hi (k := 5) (a₀ := 1) (by omega) h97 h0)
            (notMem_collapsed_of_zero_part01 hBuc h0 (by omega) hn1)
          omega
        · omega

end VaughanCert

end FranklHeightSix
