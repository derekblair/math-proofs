import Mathproofs.Combinatorics.TernaryTokushigeJoint

/-!
# Adjoint upper envelopes and branch-and-bound for packed joint distributions

For a list of block banks and a non-negative window weight vector `W` of length `L + 1`,
bounding `∑ c, D[c] * W[c]` over every product `D = P_0 * … * P_{m-1}` of bank elements by
brute-force leaf enumeration is infeasible when the product tree has millions of leaves.

Instead we work with *adjoint upper envelopes*: for a block distribution `P` of degree `d` and a
weight vector `E` of length `pref + d + 1`, the adjoint vector `adj P E` at `a ≤ pref` is
`∑ b ≤ d, P[b] * E[a + b]`. By adjointness of convolution (`ip_conv_eq_adj`),
`⟨Q * P, E⟩ = ⟨Q, adj P E⟩`. If an envelope vector `E'` dominates `adj P E` entrywise for every
`P` in the bank, then `⟨Q * P, E⟩ ≤ ⟨Q, E'⟩` for every non-negative prefix distribution `Q`.

In packed base `B = 2^w`, the reversed envelope `R' = RstarOf B E'` dominates every reversed
adjoint `((p * R) >>> (w * d)) % 2^(w * (pref + 1))` simultaneously across all `pref + 1`
lanes via one SWAR bitwise check (`swarLeMask`), provided every entry is below `2^(w - 1)`.
A chain of such envelopes `R_0, R_1, …, R_m = RstarOf B W` turns the product search into a
branch-and-bound DFS (`bnbOK`): whenever `⟨Q, E_t⟩ ≤ bound`, the entire subtree below `Q` is
pruned in one packed multiplication.

Nothing here depends on `k`, words, or centres.
-/

namespace TokushigeJointEnv

open PackedConv PackedCoeff BlockDist PackedWindows TokushigeJoint
open HammingCover (sumTo sumTo_congr sumTo_zero sumTo_add sumTo_swap)

/-! ## SWAR lane arithmetic in base `2^w` -/

/-- The all-ones lane vector in base `2^w` of length `n`: `∑_{k < n} (2^w)^k`. -/
def onesVec (w : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + 2 ^ w * onesVec w n

/-- Closed-form computation of `onesVec` in one division. -/
def onesVecFast (w n : Nat) : Nat := (2 ^ (w * n) - 1) / (2 ^ w - 1)

theorem onesVec_mul (w : Nat) : ∀ n, (2 ^ w - 1) * onesVec w n = 2 ^ (w * n) - 1
  | 0 => by simp [onesVec]
  | n + 1 => by
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (w * n) := Nat.one_le_two_pow
    have hpow : 2 ^ (w * n + w) = 2 ^ w * 2 ^ (w * n) := by
      rw [Nat.add_comm, Nat.pow_add]
    simp only [onesVec, Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_left_comm, onesVec_mul w n, hpow]
    have h3 : 2 ^ w * (2 ^ (w * n) - 1) = 2 ^ w * 2 ^ (w * n) - 2 ^ w := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [h3]
    have h4 : 2 ^ w ≤ 2 ^ w * 2 ^ (w * n) := Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem onesVecFast_eq (w n : Nat) (hw : 1 ≤ w) : onesVecFast w n = onesVec w n := by
  have hpos : 0 < 2 ^ w - 1 := by
    have : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    omega
  unfold onesVecFast
  rw [← onesVec_mul w n, Nat.mul_div_cancel_left _ hpos]

/-- Bitwise AND distributes over a low `w`-bit limb and a high shifted quotient. -/
theorem land_split (w x y u v : Nat) (hx : x < 2 ^ w) (hu : u < 2 ^ w) :
    (x + 2 ^ w * y) &&& (u + 2 ^ w * v) = (x &&& u) + 2 ^ w * (y &&& v) := by
  have hW : 0 < 2 ^ w := Nat.two_pow_pos w
  have hmod : ((x + 2 ^ w * y) &&& (u + 2 ^ w * v)) % 2 ^ w = x &&& u := by
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hu]
  have hdiv : ((x + 2 ^ w * y) &&& (u + 2 ^ w * v)) / 2 ^ w = y &&& v := by
    rw [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ hW, Nat.add_mul_div_left _ _ hW,
      Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hu, Nat.zero_add, Nat.zero_add]
  have hsp : ((x + 2 ^ w * y) &&& (u + 2 ^ w * v)) =
      2 ^ w * (((x + 2 ^ w * y) &&& (u + 2 ^ w * v)) / 2 ^ w) +
        ((x + 2 ^ w * y) &&& (u + 2 ^ w * v)) % 2 ^ w :=
    (Nat.div_add_mod _ _).symm
  rw [hsp, hmod, hdiv, Nat.add_comm]

theorem two_pow_eq_two_mul_half (w : Nat) (hw : 1 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  calc 2 ^ w = 2 ^ ((w - 1) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (w - 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem lt_half_of_land_half_eq_zero {w x : Nat} (hw : 1 ≤ w) (hx : x < 2 ^ w)
    (h : x &&& 2 ^ (w - 1) = 0) : x < 2 ^ (w - 1) := by
  by_cases hlt : x < 2 ^ (w - 1)
  · exact hlt
  · exfalso
    have h1 : 2 ^ (w - 1) ≤ x := Nat.le_of_not_lt hlt
    have h2 : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_eq_two_mul_half w hw
    have hdiv : x / 2 ^ (w - 1) = 1 := by
      have hge1 : 1 ≤ x / 2 ^ (w - 1) := Nat.div_pos h1 (Nat.two_pow_pos (w - 1))
      have hlt2 : x / 2 ^ (w - 1) < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      omega
    have htb : x.testBit (w - 1) = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      rfl
    have htb2 : (x &&& 2 ^ (w - 1)).testBit (w - 1) = true := by
      rw [Nat.testBit_and, htb, Nat.testBit_two_pow_self]
      rfl
    rw [h, Nat.zero_testBit] at htb2
    cases htb2

theorem half_le_of_land_half_eq_half {w x : Nat}
    (h : x &&& 2 ^ (w - 1) = 2 ^ (w - 1)) : 2 ^ (w - 1) ≤ x := by
  by_cases hge : 2 ^ (w - 1) ≤ x
  · exact hge
  · exfalso
    have h1 : x < 2 ^ (w - 1) := Nat.lt_of_not_le hge
    have htb : x.testBit (w - 1) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h1]
      rfl
    have htb2 : (x &&& 2 ^ (w - 1)).testBit (w - 1) = false := by
      rw [Nat.testBit_and, htb]
      rfl
    rw [h, Nat.testBit_two_pow_self] at htb2
    cases htb2

theorem div_mod_split (W x : Nat) : x = x % W + W * (x / W) := by
  rw [Nat.add_comm]
  exact (Nat.div_add_mod x W).symm

/-- If the sentinel mask has zero overlap with `X`, every `w`-bit lane of `X` is below `2^(w-1)`. -/
theorem swar_hi_zero (w : Nat) (hw : 1 ≤ w) : ∀ (n X : Nat),
    X &&& (2 ^ (w - 1) * onesVec w n) = 0 →
    ∀ k < n, (X / (2 ^ w) ^ k) % 2 ^ w < 2 ^ (w - 1)
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, X, h, k, hk => by
    have hW : 0 < 2 ^ w := Nat.two_pow_pos w
    have hhalf : 2 ^ (w - 1) < 2 ^ w := by
      have := two_pow_eq_two_mul_half w hw
      have := Nat.two_pow_pos (w - 1)
      omega
    have hM : 2 ^ (w - 1) * onesVec w (n + 1) =
        2 ^ (w - 1) + 2 ^ w * (2 ^ (w - 1) * onesVec w n) := by
      simp only [onesVec, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    rw [hM] at h
    have hX := div_mod_split (2 ^ w) X
    conv at h => lhs; lhs; rw [hX]
    rw [land_split w (X % 2 ^ w) (X / 2 ^ w) (2 ^ (w - 1)) _ (Nat.mod_lt X hW) hhalf] at h
    have hlo : (X % 2 ^ w) &&& 2 ^ (w - 1) = 0 := by omega
    have hhi : (X / 2 ^ w) &&& (2 ^ (w - 1) * onesVec w n) = 0 := by
      have : 2 ^ w * ((X / 2 ^ w) &&& (2 ^ (w - 1) * onesVec w n)) = 0 := by omega
      exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
    cases k with
    | zero =>
      simp only [Nat.pow_zero, Nat.div_one]
      exact lt_half_of_land_half_eq_zero hw (Nat.mod_lt X hW) hlo
    | succ k =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      exact swar_hi_zero w hw n (X / 2 ^ w) hhi k (by omega)

/-- **SWAR lanewise `≤`:** when every lane of `A` and `B` is below `2^(w-1)`, a single
subtract-and-mask check proves every lane of `A` is at most the corresponding lane of `B`. -/
theorem swar_le_digits (w : Nat) (hw : 1 ≤ w) : ∀ (n A B : Nat),
    (∀ k < n, (A / (2 ^ w) ^ k) % 2 ^ w < 2 ^ (w - 1)) →
    (∀ k < n, (B / (2 ^ w) ^ k) % 2 ^ w < 2 ^ (w - 1)) →
    ((B + 2 ^ (w - 1) * onesVec w n - A) &&& (2 ^ (w - 1) * onesVec w n)) =
      2 ^ (w - 1) * onesVec w n →
    ∀ k < n, (A / (2 ^ w) ^ k) % 2 ^ w ≤ (B / (2 ^ w) ^ k) % 2 ^ w
  | 0, _, _, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, A, B, hA, hB, hchk, k, hk => by
    have hW : 0 < 2 ^ w := Nat.two_pow_pos w
    have h2 : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_eq_two_mul_half w hw
    have hHpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos (w - 1)
    have hhalf : 2 ^ (w - 1) < 2 ^ w := by omega
    have hM : 2 ^ (w - 1) * onesVec w (n + 1) =
        2 ^ (w - 1) + 2 ^ w * (2 ^ (w - 1) * onesVec w n) := by
      simp only [onesVec, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    let a := A % 2 ^ w
    let A' := A / 2 ^ w
    let b := B % 2 ^ w
    let B' := B / 2 ^ w
    let M' := 2 ^ (w - 1) * onesVec w n
    have hM' : 2 ^ (w - 1) * onesVec w (n + 1) = 2 ^ (w - 1) + 2 ^ w * M' := hM
    have ha : a < 2 ^ (w - 1) := by simpa [a] using hA 0 (Nat.zero_lt_succ n)
    have hb : b < 2 ^ (w - 1) := by simpa [b] using hB 0 (Nat.zero_lt_succ n)
    have hAsplit : A = a + 2 ^ w * A' := div_mod_split (2 ^ w) A
    have hBsplit : B = b + 2 ^ w * B' := div_mod_split (2 ^ w) B
    have hhi_le : A' ≤ B' + M' := by
      by_cases hle : A' ≤ B' + M'
      · exact hle
      · exfalso
        have hgt : B' + M' + 1 ≤ A' := by omega
        have hsub0 : B + 2 ^ (w - 1) * onesVec w (n + 1) - A = 0 := by
          have h1 : B + 2 ^ (w - 1) * onesVec w (n + 1) = (b + 2 ^ (w - 1)) + 2 ^ w * (B' + M') := by
            rw [hBsplit, hM', Nat.mul_add]; omega
          have h2' : (b + 2 ^ (w - 1)) + 2 ^ w * (B' + M') < 2 ^ w * (B' + M' + 1) := by
            rw [Nat.mul_succ]; omega
          have h3' : 2 ^ w * (B' + M' + 1) ≤ 2 ^ w * A' := Nat.mul_le_mul_left _ hgt
          have h4' : 2 ^ w * A' ≤ A := by rw [hAsplit]; omega
          omega
        rw [hsub0, Nat.zero_and] at hchk
        rw [hM'] at hchk
        omega
    have hsub : B + 2 ^ (w - 1) * onesVec w (n + 1) - A =
        (b + 2 ^ (w - 1) - a) + 2 ^ w * (B' + M' - A') := by
      rw [hBsplit, hAsplit, hM']
      have hmul : 2 ^ w * (B' + M' - A') = 2 ^ w * (B' + M') - 2 ^ w * A' :=
        Nat.mul_sub_left_distrib _ _ _
      have hmul_le : 2 ^ w * A' ≤ 2 ^ w * (B' + M') := Nat.mul_le_mul_left _ hhi_le
      have hmul_add : 2 ^ w * (B' + M') = 2 ^ w * B' + 2 ^ w * M' := Nat.mul_add _ _ _
      omega
    have hd_lt : b + 2 ^ (w - 1) - a < 2 ^ w := by omega
    rw [hsub, hM, land_split w _ _ (2 ^ (w - 1)) M' hd_lt hhalf] at hchk
    have hland_lt : ((b + 2 ^ (w - 1) - a) &&& 2 ^ (w - 1)) < 2 ^ w :=
      Nat.lt_of_le_of_lt Nat.and_le_right hhalf
    have hlo_eq : (b + 2 ^ (w - 1) - a) &&& 2 ^ (w - 1) = 2 ^ (w - 1) := by
      have hmod := congrArg (· % 2 ^ w) hchk
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hland_lt,
        Nat.mod_eq_of_lt hhalf] at hmod
      exact hmod
    have hhi_eq : (B' + M' - A') &&& M' = M' := by
      have hdiv := congrArg (· / 2 ^ w) hchk
      simp only [Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hland_lt,
        Nat.div_eq_of_lt hhalf, Nat.zero_add] at hdiv
      exact hdiv
    cases k with
    | zero =>
      simp only [Nat.pow_zero, Nat.div_one]
      have hge := half_le_of_land_half_eq_half hlo_eq
      change a ≤ b
      omega
    | succ k =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      refine swar_le_digits w hw n A' B' ?_ ?_ hhi_eq k (by omega)
      · intro j hj
        have := hA (j + 1) (by omega)
        rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at this
      · intro j hj
        have := hB (j + 1) (by omega)
        rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at this

/-- SWAR lanewise `≤` Boolean check with a precomputed sentinel mask `mask`. -/
def swarLeMask (mask A B : Nat) : Bool :=
  (((B + mask) - A) &&& mask) == mask

/-- Constant vector with value `M` in every lane of `0..n-1`. -/
theorem constVec_digit (w M : Nat) (hM : M < 2 ^ w) : ∀ n k, k < n →
    (M * onesVec w n / (2 ^ w) ^ k) % 2 ^ w = M
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, 0, _ => by
    simp only [onesVec, Nat.mul_add, Nat.mul_one, Nat.pow_zero, Nat.div_one,
      Nat.mul_left_comm M (2 ^ w), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hM]
  | n + 1, k + 1, hk => by
    have hW : 0 < 2 ^ w := Nat.two_pow_pos w
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    have hdiv : M * onesVec w (n + 1) / 2 ^ w = M * onesVec w n := by
      simp only [onesVec, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm M (2 ^ w)]
      rw [Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hM, Nat.zero_add]
    rw [hdiv]
    exact constVec_digit w M hM n k (by omega)

/-- Kernel check that `R` packs a length-`len` vector with every entry at most `M < 2^(w-1)`. -/
def envValid (w len M R : Nat) : Bool :=
  let ones := onesVecFast w len
  let mask := 2 ^ (w - 1) * ones
  decide (M < 2 ^ (w - 1)) && ((R >>> (w * len)) == 0) &&
    ((R &&& mask) == 0) && swarLeMask mask R (M * ones)

/-- The length-`len` weight vector decoded in reverse order from a packed `R`:
`vecOfR w len R` has entry `a` equal to lane `len - 1 - a` of `R`. -/
def vecOfR (w len R : Nat) : List Nat :=
  (List.range len).map fun a => (R / (2 ^ w) ^ (len - 1 - a)) % 2 ^ w

theorem vecOfR_length (w len R : Nat) : (vecOfR w len R).length = len := by
  simp [vecOfR]

theorem vecOfR_getD (w len R a : Nat) :
    (vecOfR w len R).getD a 0 =
      if a < len then (R / (2 ^ w) ^ (len - 1 - a)) % 2 ^ w else 0 :=
  getD_map_range len _ a

theorem enc_digitsOf_of_lt (B : Nat) (hB : 0 < B) : ∀ (len R : Nat), R < B ^ len →
    enc B (digitsOf B len R) = R
  | 0, R, hR => by
    simp only [Nat.pow_zero] at hR
    have : R = 0 := by omega
    subst this; rfl
  | len + 1, R, hR => by
    simp only [digitsOf, enc]
    have hlt : R / B < B ^ len := by
      rw [Nat.pow_succ'] at hR
      exact Nat.div_lt_of_lt_mul hR
    rw [enc_digitsOf_of_lt B hB len (R / B) hlt]
    exact (div_mod_split B R).symm

theorem digitsOf_eq_range (B : Nat) : ∀ (len R : Nat),
    digitsOf B len R = (List.range len).map fun u => (R / B ^ u) % B := by
  intro len R
  apply List.ext_getElem
  · simp [digitsOf_length]
  · intro i h1 _
    have hi : i < len := by simpa [digitsOf_length] using h1
    have hget := getD_digitsOf B len i R hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hget
    simp [hget]

theorem RstarOf_vecOfR {w len R : Nat} (hR : R < (2 ^ w) ^ len) :
    RstarOf (2 ^ w) (vecOfR w len R) = R := by
  unfold RstarOf
  rw [vecOfR_length]
  have he : ((List.range len).map fun u => (vecOfR w len R).getD (len - 1 - u) 0) =
      digitsOf (2 ^ w) len R := by
    rw [digitsOf_eq_range]
    apply List.map_congr_left
    intro u hu
    have hu' : u < len := List.mem_range.mp hu
    have hlt : len - 1 - u < len := by omega
    rw [vecOfR_getD, ite_eq_left hlt]
    have hsub : len - 1 - (len - 1 - u) = u := by omega
    rw [hsub]
  rw [he]
  exact enc_digitsOf_of_lt (2 ^ w) (Nat.two_pow_pos w) len R hR

theorem vecOfR_RstarOf {w : Nat} (hw : 1 ≤ w) (W : List Nat) (hW : ∀ x ∈ W, x < 2 ^ w) :
    vecOfR w W.length (RstarOf (2 ^ w) W) = W := by
  have hB2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hrev : ∀ d ∈ (List.range W.length).map (fun u => W.getD (W.length - 1 - u) 0), d < 2 ^ w := by
    intro d hd
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
    have hu' : u < W.length := List.mem_range.mp hu
    exact hW _ (mem_of_getD (by omega))
  apply List.ext_getElem
  · simp [vecOfR_length]
  · intro i h1 h2
    have hi : i < W.length := h2
    simp only [vecOfR, List.getElem_map, List.getElem_range]
    unfold RstarOf
    rw [getD_enc hB2 _ hrev, getD_map_range]
    have hlt : W.length - 1 - i < W.length := by omega
    rw [ite_eq_left hlt, show W.length - 1 - (W.length - 1 - i) = i by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem envValid_facts {w len M R : Nat} (hw : 1 ≤ w) (h : envValid w len M R = true) :
    M < 2 ^ (w - 1) ∧ R < (2 ^ w) ^ len ∧
      (∀ k < len, (R / (2 ^ w) ^ k) % 2 ^ w ≤ M) ∧
      (∀ a < len, (vecOfR w len R).getD a 0 ≤ M) ∧
      RstarOf (2 ^ w) (vecOfR w len R) = R := by
  simp only [envValid, swarLeMask, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hM, hshr⟩, hzero⟩, hle⟩ := h
  rw [onesVecFast_eq w len hw] at hzero hle
  have hlt : R < (2 ^ w) ^ len := by
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul] at hshr
    have hpos : 0 < (2 ^ w) ^ len := Nat.pow_pos (Nat.two_pow_pos w)
    by_cases h : R < (2 ^ w) ^ len
    · exact h
    · exfalso
      have : 1 ≤ R / (2 ^ w) ^ len := Nat.div_pos (Nat.le_of_not_lt h) hpos
      omega
  have hRhi : ∀ k < len, (R / (2 ^ w) ^ k) % 2 ^ w < 2 ^ (w - 1) :=
    swar_hi_zero w hw len R hzero
  have hMlt : M < 2 ^ w := by
    have := two_pow_eq_two_mul_half w hw
    omega
  have hCdig : ∀ k < len, (M * onesVec w len / (2 ^ w) ^ k) % 2 ^ w < 2 ^ (w - 1) := by
    intro k hk
    rw [constVec_digit w M hMlt len k hk]
    exact hM
  have hdig : ∀ k < len, (R / (2 ^ w) ^ k) % 2 ^ w ≤ M := by
    intro k hk
    have := swar_le_digits w hw len R (M * onesVec w len) hRhi hCdig hle k hk
    rwa [constVec_digit w M hMlt len k hk] at this
  refine ⟨hM, hlt, hdig, ?_, RstarOf_vecOfR hlt⟩
  intro a ha
  rw [vecOfR_getD, ite_eq_left ha]
  exact hdig (len - 1 - a) (by omega)

/-! ## Inner products, convolution identities, and adjointness -/

/-- The inner product `∑_{c < N} D[c] * E[c]`. -/
def ip (N : Nat) (D E : List Nat) : Nat :=
  sumTo (fun c => D.getD c 0 * E.getD c 0) N

theorem ip_congr_left {N : Nat} {D₁ D₂ E : List Nat}
    (h : ∀ c < N, D₁.getD c 0 = D₂.getD c 0) : ip N D₁ E = ip N D₂ E :=
  sumTo_congr _ _ _ fun c hc => by rw [h c hc]

theorem getD_conv_assoc (A B C : List Nat) (k : Nat) :
    (conv A (conv B C)).getD k 0 = (conv (conv A B) C).getD k 0 := by
  let base := max 2 (A.sum * B.sum * C.sum + 2)
  have hB2 : 2 ≤ base := Nat.le_max_left _ _
  have h1 : ∀ d ∈ conv A (conv B C), d < base := by
    intro d hd
    have hle := le_sum_of_mem hd
    rw [sum_conv, sum_conv, ← Nat.mul_assoc] at hle
    exact Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right _ _))
  have h2 : ∀ d ∈ conv (conv A B) C, d < base := by
    intro d hd
    have hle := le_sum_of_mem hd
    rw [sum_conv, sum_conv] at hle
    exact Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right _ _))
  rw [← getD_enc hB2 _ h1 k, ← getD_enc hB2 _ h2 k,
    enc_conv, enc_conv, enc_conv, enc_conv, Nat.mul_assoc]

theorem getD_conv_one_left (D : List Nat) (k : Nat) : (conv [1] D).getD k 0 = D.getD k 0 := by
  let base := max 2 (D.sum + 2)
  have hB2 : 2 ≤ base := Nat.le_max_left _ _
  have h1 : ∀ d ∈ conv [1] D, d < base := by
    intro d hd
    have hle := le_sum_of_mem hd
    rw [sum_conv] at hle
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.one_mul] at hle
    exact Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right _ _))
  have h2 : ∀ d ∈ D, d < base := fun d hd =>
    Nat.lt_of_le_of_lt (le_sum_of_mem hd) (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right _ _))
  rw [← getD_enc hB2 _ h1 k, ← getD_enc hB2 _ h2 k, enc_conv]
  simp [enc]

theorem getD_conv_one_right (D : List Nat) (k : Nat) : (conv D [1]).getD k 0 = D.getD k 0 := by
  let base := max 2 (D.sum + 2)
  have hB2 : 2 ≤ base := Nat.le_max_left _ _
  have h1 : ∀ d ∈ conv D [1], d < base := by
    intro d hd
    have hle := le_sum_of_mem hd
    rw [sum_conv] at hle
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.mul_one] at hle
    exact Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right _ _))
  have h2 : ∀ d ∈ D, d < base := fun d hd =>
    Nat.lt_of_le_of_lt (le_sum_of_mem hd) (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right _ _))
  rw [← getD_enc hB2 _ h1 k, ← getD_enc hB2 _ h2 k, enc_conv]
  simp [enc]

/-- **Adjointness of convolution:** `⟨Q * P, E⟩ = ∑_a Q[a] * (∑_b P[b] * E[a + b])`. -/
theorem ip_conv_eq_adj (Q P E : List Nat) (N : Nat) (hN : Q.length + P.length ≤ N + 1) :
    ip N (conv Q P) E =
      sumTo (fun a => Q.getD a 0 * sumTo (fun b => P.getD b 0 * E.getD (a + b) 0) P.length)
        Q.length := by
  unfold ip
  calc
    sumTo (fun c => (conv Q P).getD c 0 * E.getD c 0) N
        = sumTo (fun c => sumTo (fun a => Q.getD a 0 * getDSub P c a * E.getD c 0) Q.length) N := by
      apply sumTo_congr
      intro c _
      rw [getD_conv_sum, ← sumTo_mul_right]
    _ = sumTo (fun a => sumTo (fun c => Q.getD a 0 * getDSub P c a * E.getD c 0) N) Q.length :=
      sumTo_swap _ N Q.length
    _ = sumTo (fun a => Q.getD a 0 * sumTo (fun b => P.getD b 0 * E.getD (a + b) 0) P.length)
          Q.length := by
      apply sumTo_congr
      intro a ha
      have hpull : sumTo (fun c => Q.getD a 0 * getDSub P c a * E.getD c 0) N =
          Q.getD a 0 * sumTo (fun c => getDSub P c a * E.getD c 0) N := by
        rw [← sumTo_mul_left]
        apply sumTo_congr
        intro c _
        exact Nat.mul_assoc _ _ _
      rw [hpull]
      congr 1
      have haN : a ≤ N := by
        cases P with
        | nil => omega
        | cons _ _ => simp only [List.length_cons] at hN; omega
      have hsplit : ∀ (m : Nat), a + m ≤ N →
          sumTo (fun c => getDSub P c a * E.getD c 0) (a + m) =
            sumTo (fun b => P.getD b 0 * E.getD (a + b) 0) m := by
        intro m
        induction m with
        | zero =>
          intro _
          rw [Nat.add_zero]
          have hz : ∀ k, k ≤ a → sumTo (fun c => getDSub P c a * E.getD c 0) k = 0 := by
            intro k
            induction k with
            | zero => intro _; rfl
            | succ k ihk =>
              intro hk
              rw [sumTo, ihk (by omega)]
              simp [getDSub, show ¬(a ≤ k) by omega]
          exact hz a (Nat.le_refl a)
        | succ m ihm =>
          intro hm
          rw [Nat.add_succ, sumTo, sumTo, ihm (by omega)]
          simp [getDSub, show a ≤ a + m by omega, Nat.add_sub_cancel_left]
      have hN' : a + (N - a) = N := Nat.add_sub_of_le haN
      rw [← hN', hsplit (N - a) (by omega)]
      have hPlen : P.length ≤ N - a := by omega
      exact sumTo_trim (fun b => P.getD b 0 * E.getD (a + b) 0) hPlen (fun b hb _ => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hb, Option.getD_none, Nat.zero_mul])

/-! ## Packed adjoint envelope steps -/

/-- One step of the adjoint upper-envelope check in base `2^w`: for every `p ∈ bank` of degree
`deg` and mass `tau`, the reversed adjoint `((p * Rnext) >>> (w * deg)) % 2^(w * (pref + 1))`
is lanewise `≤ R`. -/
def envStepOK (w deg tau pref Mnext R Rnext : Nat) (bank : List Nat) : Bool :=
  let len := pref + 1
  let M := tau * Mnext
  let ones := onesVecFast w len
  let mask := 2 ^ (w - 1) * ones
  let modPow := 2 ^ (w * len)
  let shift := w * deg
  envValid w len M R &&
    bank.all fun p =>
      let A := ((p * Rnext) >>> shift) % modPow
      swarLeMask mask A R

/-- A bank satisfies `JointBankValid B deg tau bank` when every member packs a length-`deg + 1`
distribution of total mass `tau`. -/
def JointBankValid (B deg tau : Nat) (bank : List Nat) : Prop :=
  ∀ p ∈ bank, ValidLen B tau (deg + 1) p

theorem jointBankValid_of_check {B deg tau : Nat} {bank : List Nat}
    (h : bank.all (validOK B tau (deg + 1)) = true) :
    JointBankValid B deg tau bank := fun p hp =>
  validLen_of_validOK (List.all_eq_true.mp h p hp)

theorem list_sum_le_of_all_le : ∀ {L : List Nat} {M : Nat},
    (∀ d ∈ L, d ≤ M) → L.sum ≤ L.length * M
  | [], _, _ => by simp
  | x :: xs, M, h => by
    have hx : x ≤ M := h x List.mem_cons_self
    have hxs := list_sum_le_of_all_le (fun d hd => h d (List.mem_cons_of_mem _ hd))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- O(1)-operation SWAR bank validity check in base `2 ^ w`: checks every entry of `bank` packs a
length-`(deg + 1)` distribution of total mass `tau`, reusing the sentinel mask across the bank. -/
def bankValidFastOK (w deg tau : Nat) (bank : List Nat) : Bool :=
  let len := deg + 1
  let B := 2 ^ w
  let ones := onesVecFast w len
  let mask := 2 ^ (w - 1) * ones
  let cap := tau * ones
  decide (len * tau < B - 1) && decide (tau < 2 ^ (w - 1)) &&
    bank.all fun x =>
      ((x >>> (w * len)) == 0) && ((x &&& mask) == 0) &&
        swarLeMask mask x cap && ((x % (B - 1)) == tau)

theorem jointBankValid_of_fastCheck {w deg tau : Nat} {bank : List Nat} (hw : 1 ≤ w)
    (h : bankValidFastOK w deg tau bank = true) :
    JointBankValid (2 ^ w) deg tau bank := by
  simp only [bankValidFastOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨hprod, htau⟩, hall⟩ := h
  intro x hx
  obtain ⟨⟨⟨hshr, hzero⟩, hswar⟩, hmod⟩ := hall x hx
  have hv : envValid w (deg + 1) tau x = true := by
    simp only [envValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨htau, hshr⟩, hzero⟩, hswar⟩
  have hf := envValid_facts hw hv
  let D := digitsOf (2 ^ w) (deg + 1) x
  have hDlen : D.length = deg + 1 := digitsOf_length (2 ^ w) (deg + 1) x
  have hDenc : enc (2 ^ w) D = x := enc_digitsOf_of_lt (2 ^ w) (Nat.two_pow_pos w) (deg + 1) x hf.2.1
  have hDall : ∀ d ∈ D, d ≤ tau := by
    intro d hd
    rw [show D = (List.range (deg + 1)).map (fun u => (x / (2 ^ w) ^ u) % 2 ^ w) from
      digitsOf_eq_range (2 ^ w) (deg + 1) x] at hd
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
    exact hf.2.2.1 u (List.mem_range.mp hu)
  have hDsum_lt : D.sum < 2 ^ w - 1 := by
    have h1 := list_sum_le_of_all_le hDall
    rw [hDlen] at h1
    omega
  have hB2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hsum : D.sum = tau := by
    have hm := enc_mod hB2 D
    rw [hDenc, hmod, Nat.mod_eq_of_lt hDsum_lt] at hm
    exact hm.symm
  exact ⟨D, hDenc.symm, hsum, hDlen⟩

/-- **Soundness of one adjoint envelope step.** -/
theorem envStepOK_sound {w deg tau pref Mnext R Rnext : Nat} {bank : List Nat}
    (hw : 1 ≤ w)
    (hvalidNext : envValid w (pref + deg + 1) Mnext Rnext = true)
    (hstep : envStepOK w deg tau pref Mnext R Rnext bank = true)
    {Q P : List Nat} (hQlen : Q.length ≤ pref + 1)
    (hPmem : enc (2 ^ w) P ∈ bank) (hPlen : P.length = deg + 1) (hPsum : P.sum = tau) :
    ip (pref + deg + 1) (conv Q P) (vecOfR w (pref + deg + 1) Rnext) ≤
      ip (pref + 1) Q (vecOfR w (pref + 1) R) := by
  simp only [envStepOK, Bool.and_eq_true, List.all_eq_true] at hstep
  obtain ⟨hvalid, hall⟩ := hstep
  have hf := envValid_facts hw hvalid
  have hfn := envValid_facts hw hvalidNext
  have hMlt : tau * Mnext < 2 ^ (w - 1) := hf.1
  have hB2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hHlt : 2 ^ (w - 1) < 2 ^ w := by
    have := two_pow_eq_two_mul_half w hw
    have := Nat.two_pow_pos (w - 1)
    omega
  let Enext := vecOfR w (pref + deg + 1) Rnext
  let E := vecOfR w (pref + 1) R
  let revEnext := (List.range Enext.length).map fun u => Enext.getD (Enext.length - 1 - u) 0
  have hEnlen : Enext.length = pref + deg + 1 := vecOfR_length _ _ _
  have hRnext_eq : Rnext = enc (2 ^ w) revEnext := hfn.2.2.2.2.symm
  have hconv_lt : ∀ j, (conv P revEnext).getD j 0 < 2 ^ (w - 1) := by
    intro j
    have hle := getD_conv_rev_le Mnext P Enext (fun i => by
      rw [vecOfR_getD]
      split
      · next hi => exact hfn.2.2.1 (pref + deg + 1 - 1 - i) (by omega)
      · exact Nat.zero_le _) j
    have hle' : (conv P revEnext).getD j 0 ≤ Mnext * P.sum := hle
    rw [hPsum, Nat.mul_comm] at hle'
    exact Nat.lt_of_le_of_lt hle' hMlt
  have hconv_dig : ∀ d ∈ conv P revEnext, d < 2 ^ w := by
    intro d hd
    have hi := List.idxOf_lt_length_of_mem hd
    have hget : (conv P revEnext).getD ((conv P revEnext).idxOf d) 0 = d := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      simp
    have := hconv_lt ((conv P revEnext).idxOf d)
    rw [hget] at this
    exact Nat.lt_trans this hHlt
  let p := enc (2 ^ w) P
  let A := ((p * Rnext) >>> (w * deg)) % (2 ^ (w * (pref + 1)))
  have hA_digit : ∀ k < pref + 1,
      (A / (2 ^ w) ^ k) % 2 ^ w = (conv P revEnext).getD (deg + k) 0 := by
    intro k hk
    have hmod_div : (A / (2 ^ w) ^ k) % 2 ^ w =
        (((p * Rnext) >>> (w * deg)) / (2 ^ w) ^ k) % 2 ^ w := by
      have hpow : 2 ^ (w * (pref + 1)) = (2 ^ w) ^ k * ((2 ^ w) * (2 ^ w) ^ (pref - k)) := by
        rw [Nat.pow_mul, ← Nat.pow_succ', ← Nat.pow_add]
        congr 1; omega
      let X := (p * Rnext) >>> (w * deg)
      have hdiv1 : (X % ((2 ^ w) ^ k * ((2 ^ w) * (2 ^ w) ^ (pref - k)))) / (2 ^ w) ^ k =
          (X / (2 ^ w) ^ k) % ((2 ^ w) * (2 ^ w) ^ (pref - k)) := by
        rw [Nat.mod_mul_right_div_self]
      change (X % 2 ^ (w * (pref + 1)) / (2 ^ w) ^ k) % 2 ^ w = (X / (2 ^ w) ^ k) % 2 ^ w
      rw [hpow, hdiv1, Nat.mod_mul_right_mod]
    rw [hmod_div, Nat.shiftRight_eq_div_pow, Nat.pow_mul, Nat.div_div_eq_div_mul,
      ← Nat.pow_add, hRnext_eq, ← enc_conv]
    exact getD_enc hB2 (conv P revEnext) hconv_dig (deg + k)
  have hchk := hall p hPmem
  simp only [swarLeMask, beq_iff_eq] at hchk
  rw [onesVecFast_eq w (pref + 1) hw] at hchk
  have hA_hi : ∀ k < pref + 1, (A / (2 ^ w) ^ k) % 2 ^ w < 2 ^ (w - 1) := by
    intro k hk
    rw [hA_digit k hk]
    exact hconv_lt (deg + k)
  have hR_hi : ∀ k < pref + 1, (R / (2 ^ w) ^ k) % 2 ^ w < 2 ^ (w - 1) := fun k hk =>
    Nat.lt_of_le_of_lt (hf.2.2.1 k hk) hMlt
  have hle_dig := swar_le_digits w hw (pref + 1) A R hA_hi hR_hi hchk
  have hQP_len : Q.length + P.length ≤ (pref + deg + 1) + 1 := by omega
  rw [ip_conv_eq_adj Q P Enext (pref + deg + 1) hQP_len]
  have htrim : ip (pref + 1) Q E = sumTo (fun a => Q.getD a 0 * E.getD a 0) Q.length :=
    sumTo_trim _ hQlen (fun i hi _ => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none, Nat.zero_mul])
  rw [htrim]
  apply sumTo_le
  intro a ha
  apply Nat.mul_le_mul_left
  have ha' : a < pref + 1 := by omega
  let k := pref - a
  have hk : k < pref + 1 := by omega
  have hstep_a := hle_dig k hk
  rw [hA_digit k hk] at hstep_a
  have hadj_eq : (conv P revEnext).getD (deg + k) 0 =
      sumTo (fun b => P.getD b 0 * Enext.getD (a + b) 0) P.length := by
    rw [getD_conv_sum]
    apply sumTo_congr
    intro b hb
    have hb' : b ≤ deg := by omega
    have hle1 : b ≤ deg + k := by omega
    have hlt1 : deg + k - b < Enext.length := by rw [hEnlen]; omega
    have hidx : Enext.length - 1 - (deg + k - b) = a + b := by rw [hEnlen]; omega
    simp only [getDSub, hle1, ite_true, revEnext, getD_rev, hlt1, hidx]
  rw [hadj_eq] at hstep_a
  have hEa : E.getD a 0 = (R / (2 ^ w) ^ k) % 2 ^ w := by
    simp only [E, vecOfR_getD, ha', ite_true]
    have : pref + 1 - 1 - a = k := by omega
    rw [this]
  rw [hEa]
  exact hstep_a

/-! ## Envelope chains and branch-and-bound DFS -/

/-- One level of a branch-and-bound plan: whether it begins a new equal-size group, the block
degree `deg` (`24 * s` for `k = 7`), block mass `tau`, the bank of packed block distributions,
and the next envelope `(Rnext, prefNext, Mnext)`. -/
structure EnvLevel where
  isNew : Bool
  deg : Nat
  tau : Nat
  bank : List Nat
  Rnext : Nat
  prefNext : Nat
  Mnext : Nat

/-- Forget the envelope fields to get a `TokushigeJoint.Levels` entry. -/
def EnvLevel.toLevel (l : EnvLevel) : Bool × List Nat := (l.isNew, l.bank)

/-- Kernel check of a whole envelope chain from `(R, pref, M)` to the final exact window
`(Rfinal, L, 1)`. -/
def envChainOK (w L Rfinal : Nat) : List EnvLevel → Nat → Nat → Nat → Bool
  | [], R, pref, M => decide (pref = L ∧ M = 1 ∧ R = Rfinal) && envValid w (L + 1) 1 Rfinal
  | l :: rest, R, pref, M =>
    decide (l.prefNext = pref + l.deg ∧ M = l.tau * l.Mnext) &&
      envStepOK w l.deg l.tau pref l.Mnext R l.Rnext l.bank &&
      envChainOK w L Rfinal rest l.Rnext l.prefNext l.Mnext

theorem envChainOK_head_valid {w L Rfinal : Nat} :
    ∀ {lvls : List EnvLevel} {R pref M : Nat},
      envChainOK w L Rfinal lvls R pref M = true → envValid w (pref + 1) M R = true
  | [], R, pref, M, h => by
    simp only [envChainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, rfl, rfl⟩, hv⟩
    exact hv
  | l :: rest, R, pref, M, h => by
    simp only [envChainOK, envStepOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨_, rfl⟩, hv, _⟩, _⟩
    exact hv

/-- **Envelope-chain bound:** any valid completion of `lvls` from prefix distribution `Q` has
final inner product with `vecOfR w (L + 1) Rfinal` at most `⟨Q, vecOfR w (pref + 1) R⟩`. -/
theorem ip_convNest_le_of_envChain {w L Rfinal : Nat} (hw : 1 ≤ w) :
    ∀ (lvls : List EnvLevel) (R pref M : Nat) (Q : List Nat) (Ps : List (List Nat)),
      envChainOK w L Rfinal lvls R pref M = true →
      Q.length ≤ pref + 1 →
      Forall2 (fun l P => enc (2 ^ w) P ∈ l.bank ∧ P.length = l.deg + 1 ∧ P.sum = l.tau) lvls Ps →
      ip (L + 1) (convNest (Q :: Ps)) (vecOfR w (L + 1) Rfinal) ≤
        ip (pref + 1) Q (vecOfR w (pref + 1) R)
  | [], R, pref, M, Q, [], hchain, _, Forall2.nil => by
    simp only [envChainOK, Bool.and_eq_true, decide_eq_true_eq] at hchain
    rcases hchain with ⟨⟨rfl, rfl, rfl⟩, _⟩
    rw [ip_congr_left (D₂ := Q) (fun c _ => by simp only [convNest]; exact getD_conv_one_right Q c)]
    exact Nat.le_refl _
  | l :: rest, R, pref, M, Q, P :: Ps, hchain, hQlen, Forall2.cons hP hPs => by
    simp only [envChainOK, Bool.and_eq_true, decide_eq_true_eq] at hchain
    rcases hchain with ⟨⟨⟨hpref, hM⟩, hstep⟩, hrest⟩
    have hvalidNext := envChainOK_head_valid hrest
    have hQPlen : (conv Q P).length ≤ l.prefNext + 1 := by
      by_cases hQnil : Q = []
      · subst hQnil; simp [conv]
      · have hPnil : P ≠ [] := by intro h; rw [h] at hP; simp at hP
        rw [conv_length Q P hQnil hPnil, hP.2.1, hpref]
        omega
    have hih := ip_convNest_le_of_envChain hw rest l.Rnext l.prefNext l.Mnext (conv Q P) Ps
      hrest hQPlen hPs
    rw [ip_congr_left (D₂ := convNest (conv Q P :: Ps)) (fun c _ => by
      simp only [convNest]; exact getD_conv_assoc Q P (convNest Ps) c)]
    refine Nat.le_trans hih ?_
    rw [hpref]
    exact envStepOK_sound hw (by rwa [← hpref]) hstep hQlen hP.1 hP.2.1 hP.2.2

/-- **Branch-and-bound DFS in the kernel.** At each node `(R, pref)` with packed prefix `q`,
check `((q * R) >>> (w * pref)) % 2^w ≤ bound`. If true, prune the entire subtree; otherwise
branch over all valid nondecreasing choices in the next bank. -/
def bnbOK (w bound : Nat) : List EnvLevel → Nat → Nat → Nat → Nat → Bool
  | rest, R, pref, prev, q =>
    if Nat.ble (((q * R) >>> (w * pref)) % 2 ^ w) bound then true
    else match rest with
      | [] => false
      | l :: tail =>
        l.bank.all fun x =>
          if Nat.ble (if l.isNew then 0 else prev) x then
            bnbOK w bound tail l.Rnext l.prefNext x (q * x)
          else true

/-- **Soundness of `bnbOK`:** if the envelope chain and DFS both pass, every valid selection `Ps`
has final inner product with `vecOfR w (L + 1) Rfinal` at most `bound`. -/
theorem bnbOK_sound_go {w L Rfinal bound : Nat} (hw : 1 ≤ w) :
    ∀ (lvls : List EnvLevel) (R pref M prev : Nat) (Q : List Nat) (Ps : List (List Nat)),
      envChainOK w L Rfinal lvls R pref M = true →
      1 ≤ M →
      Q.length ≤ pref + 1 →
      Q.sum * M < 2 ^ w →
      Forall2 (fun l P => enc (2 ^ w) P ∈ l.bank ∧ P.length = l.deg + 1 ∧ P.sum = l.tau) lvls Ps →
      Sel (lvls.map EnvLevel.toLevel) prev (Ps.map (enc (2 ^ w))) →
      bnbOK w bound lvls R pref prev (enc (2 ^ w) Q) = true →
      ip (L + 1) (convNest (Q :: Ps)) (vecOfR w (L + 1) Rfinal) ≤ bound
  | lvls, R, pref, M, prev, Q, Ps, hchain, hMpos, hQlen, hQM, hPs, hsel, hbnb => by
    unfold bnbOK at hbnb
    split at hbnb
    · next hble =>
        have hle : (((enc (2 ^ w) Q * R) >>> (w * pref)) % 2 ^ w) ≤ bound :=
          of_decide_eq_true hble
        have hv := envValid_facts hw (envChainOK_head_valid hchain)
        have hB2 : 2 ≤ 2 ^ w := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
        have hHlt : 2 ^ (w - 1) < 2 ^ w := by
          have := two_pow_eq_two_mul_half w hw
          have := Nat.two_pow_pos (w - 1)
          omega
        have hQdig : ∀ d ∈ Q, d < 2 ^ w := by
          intro d hd
          have h1 := le_sum_of_mem hd
          have h2 : Q.sum ≤ Q.sum * M := Nat.le_mul_of_pos_right _ hMpos
          omega
        have hEdig : ∀ e ∈ vecOfR w (pref + 1) R, e < 2 ^ w := by
          intro e he
          have hi := List.idxOf_lt_length_of_mem he
          have hget : (vecOfR w (pref + 1) R).getD ((vecOfR w (pref + 1) R).idxOf e) 0 = e := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp
          rw [vecOfR_length] at hi
          have := hv.2.2.2.1 ((vecOfR w (pref + 1) R).idxOf e) hi
          rw [hget] at this
          exact Nat.lt_trans (Nat.lt_of_le_of_lt this hv.1) hHlt
        have hcorr : corrP w (vecOfR w (pref + 1) R) (enc (2 ^ w) Q) =
            ip (pref + 1) Q (vecOfR w (pref + 1) R) := by
          have h := corr_enc w Q (vecOfR w (pref + 1) R) hB2 hEdig
            (by rw [vecOfR_length]; exact hQlen) hQdig (fun j _ => by
              have hle' := getD_conv_rev_le M Q (vecOfR w (pref + 1) R) (fun i => by
                rw [vecOfR_getD]
                split
                · next hi => exact hv.2.2.1 (pref + 1 - 1 - i) (by omega)
                · exact Nat.zero_le _) j
              rw [Nat.mul_comm] at hle'
              exact Nat.lt_of_le_of_lt hle' hQM)
          simpa [ip, vecOfR_length] using h
        have hcorr_eq : corrP w (vecOfR w (pref + 1) R) (enc (2 ^ w) Q) =
            ((enc (2 ^ w) Q * R) >>> (w * pref)) % 2 ^ w := by
          unfold corrP
          rw [hv.2.2.2.2, vecOfR_length, Nat.add_sub_cancel]
        rw [hcorr_eq] at hcorr
        have hip_le : ip (pref + 1) Q (vecOfR w (pref + 1) R) ≤ bound := by
          rw [← hcorr]; exact hle
        exact Nat.le_trans (ip_convNest_le_of_envChain hw lvls R pref M Q Ps hchain hQlen hPs)
          hip_le
    · cases lvls with
      | nil => simp at hbnb
      | cons l tail =>
        cases Ps with
        | nil => cases hPs
        | cons P Ps' =>
          cases hPs with
          | cons hP hPs' =>
            simp only [List.map_cons, EnvLevel.toLevel, Sel] at hsel
            rcases hsel with ⟨hxmem, hxprev, hsel'⟩
            simp only [List.all_eq_true] at hbnb
            have hx := hbnb (enc (2 ^ w) P) hxmem
            have hble : Nat.ble (if l.isNew then 0 else prev) (enc (2 ^ w) P) = true :=
              decide_eq_true hxprev
            simp only [hble, ite_true] at hx
            simp only [envChainOK, Bool.and_eq_true, decide_eq_true_eq] at hchain
            rcases hchain with ⟨⟨⟨hpref, hM⟩, _⟩, hrest⟩
            have hMnext_pos : 1 ≤ l.Mnext := by
              cases hmn : l.Mnext with
              | zero => rw [hmn, Nat.mul_zero] at hM; omega
              | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
            have hQPlen : (conv Q P).length ≤ l.prefNext + 1 := by
              by_cases hQnil : Q = []
              · subst hQnil; simp [conv]
              · have hPnil : P ≠ [] := by intro h; rw [h] at hP; simp at hP
                rw [conv_length Q P hQnil hPnil, hP.2.1, hpref]
                omega
            have hQPM : (conv Q P).sum * l.Mnext < 2 ^ w := by
              rw [sum_conv, hP.2.2, Nat.mul_assoc, ← hM]
              exact hQM
            have hconv_eq : enc (2 ^ w) Q * enc (2 ^ w) P = enc (2 ^ w) (conv Q P) :=
              (enc_conv (2 ^ w) P Q).symm
            rw [hconv_eq] at hx
            rw [ip_congr_left (D₂ := convNest (conv Q P :: Ps')) (fun c _ => by
              simp only [convNest]; exact getD_conv_assoc Q P (convNest Ps') c)]
            exact bnbOK_sound_go hw tail l.Rnext l.prefNext l.Mnext (enc (2 ^ w) P) (conv Q P) Ps'
              hrest hMnext_pos hQPlen hQPM hPs' hsel' hx

/-- **Top-level soundness of `bnbOK`:** if `enc (2^w) D_real = xs.prod` for some valid selection
`xs` of `lvls`, and `D_real` has entries `< 2^w`, then `ip (L + 1) D_real W ≤ bound`. -/
theorem bnbOK_sound {w L bound M0 : Nat} {W : List Nat} (hw : 1 ≤ w)
    (hWlen : W.length = L + 1) (hWlt : ∀ x ∈ W, x < 2 ^ w)
    (lvls : List EnvLevel) (R0 : Nat)
    (hchain : envChainOK w L (RstarOf (2 ^ w) W) lvls R0 0 M0 = true)
    (hbanks : ∀ l ∈ lvls, JointBankValid (2 ^ w) l.deg l.tau l.bank)
    (hM0pos : 1 ≤ M0) (hM0lt : M0 < 2 ^ w)
    (hbnb : bnbOK w bound lvls R0 0 0 1 = true)
    {Dreal : List Nat} (hDdig : ∀ d ∈ Dreal, d < 2 ^ w)
    {xs : List Nat} (hsel : Sel (lvls.map EnvLevel.toLevel) 0 xs)
    (hprod : enc (2 ^ w) Dreal = xs.prod) :
    ip (L + 1) Dreal W ≤ bound := by
  have hB2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hrec : ∀ (ls : List EnvLevel) (prev : Nat) (ys : List Nat),
      (∀ l ∈ ls, JointBankValid (2 ^ w) l.deg l.tau l.bank) →
      Sel (ls.map EnvLevel.toLevel) prev ys →
      ∃ Ps : List (List Nat),
        Forall2 (fun l P => enc (2 ^ w) P ∈ l.bank ∧ P.length = l.deg + 1 ∧ P.sum = l.tau) ls Ps ∧
        Ps.map (enc (2 ^ w)) = ys := by
    intro ls
    induction ls with
    | nil =>
      intro prev ys _ hs
      cases ys with
      | nil => exact ⟨[], Forall2.nil, rfl⟩
      | cons _ _ => simp [Sel] at hs
    | cons l tail ih =>
      intro prev ys hb hs
      cases ys with
      | nil => simp [Sel] at hs
      | cons y ys =>
        simp only [List.map_cons, EnvLevel.toLevel, Sel] at hs
        rcases hs with ⟨hy, _, hs'⟩
        obtain ⟨P, rfl, hPsum, hPlen⟩ := hb l List.mem_cons_self y hy
        obtain ⟨Ps, hPs, hmap⟩ := ih (enc (2 ^ w) P) ys
          (fun l' hl' => hb l' (List.mem_cons_of_mem _ hl')) hs'
        exact ⟨P :: Ps, Forall2.cons ⟨hy, hPlen, hPsum⟩ hPs, by simp [hmap]⟩
  obtain ⟨Ps, hPs, hmap⟩ := hrec lvls 0 xs hbanks hsel
  have hQ1 : (1 : Nat) = enc (2 ^ w) [1] := by simp [enc]
  rw [hQ1] at hbnb
  rw [← hmap] at hsel
  have hM0_check : ([1] : List Nat).sum * M0 < 2 ^ w := by simpa using hM0lt
  have hip := bnbOK_sound_go hw lvls R0 0 M0 0 [1] Ps hchain hM0pos (by simp) hM0_check hPs hsel hbnb
  have hvecW : vecOfR w (L + 1) (RstarOf (2 ^ w) W) = W := by
    rw [← hWlen]
    exact vecOfR_RstarOf hw W hWlt
  rw [hvecW] at hip
  rw [ip_congr_left (D₂ := convNest Ps) (fun c _ => by
    simp only [convNest]; exact getD_conv_one_left (convNest Ps) c)] at hip
  have hprodPs : xs.prod = enc (2 ^ w) (convNest Ps) := by
    rw [← hmap]
    clear hmap hsel hbnb hip hchain hbanks hPs hprod
    induction Ps with
    | nil => simp [convNest, enc]
    | cons P Ps ih =>
      simp only [List.map_cons, List.prod_cons, convNest, ih, enc_conv]
  have hDsum : (convNest Ps).sum = M0 := by
    have hsum_go : ∀ (ls : List EnvLevel) (R pref M : Nat) (Qs : List (List Nat)),
        envChainOK w L (RstarOf (2 ^ w) W) ls R pref M = true →
        Forall2 (fun l P => enc (2 ^ w) P ∈ l.bank ∧ P.length = l.deg + 1 ∧ P.sum = l.tau) ls Qs →
        (convNest Qs).sum = M := by
      intro ls
      induction ls with
      | nil =>
        intro R pref M Qs hc hQ
        cases hQ
        simp only [envChainOK, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨_, rfl, _⟩, _⟩
        simp [convNest]
      | cons l tail ih =>
        intro R pref M Qs hc hQ
        cases hQ with
        | cons hP hrest =>
          simp only [envChainOK, Bool.and_eq_true, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨⟨_, hM⟩, _⟩, htc⟩
          rw [convNest, sum_conv, hP.2.2, ih _ _ _ _ htc hrest, hM]
    exact hsum_go lvls R0 0 M0 Ps hchain hPs
  have hPsdig : ∀ d ∈ convNest Ps, d < 2 ^ w := fun d hd =>
    Nat.lt_of_le_of_lt (le_sum_of_mem hd) (hDsum ▸ hM0lt)
  have hget : ∀ c < L + 1, Dreal.getD c 0 = (convNest Ps).getD c 0 := by
    intro c _
    rw [← getD_enc hB2 Dreal hDdig c, ← getD_enc hB2 (convNest Ps) hPsdig c, hprod, hprodPs]
  rw [ip_congr_left hget]
  exact hip

end TokushigeJointEnv

#print axioms TokushigeJointEnv.swar_hi_zero
#print axioms TokushigeJointEnv.swar_le_digits
#print axioms TokushigeJointEnv.envValid_facts
#print axioms TokushigeJointEnv.ip_conv_eq_adj
#print axioms TokushigeJointEnv.envStepOK_sound
#print axioms TokushigeJointEnv.ip_convNest_le_of_envChain
#print axioms TokushigeJointEnv.bnbOK_sound_go
#print axioms TokushigeJointEnv.bnbOK_sound
