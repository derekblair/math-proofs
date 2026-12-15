import Mathproofs.Combinatorics.TernaryTokushigeJointK

/-!
# Carry-free polynomial-slice branch-and-bound (`bnbSliceRaw`)

Accelerates kernel branch-and-bound for high-degree 2D joint certificates (notably `k = 9`,
`stride = 29, L = 812, w = 36`).

At a parent state `(pref, q)` with suffix envelope `Rnext` of degree `pref + d`, standard
`bnbFast` computes `nq := q * p` and `nq * Rnext` (two full-degree multiplications) for every
child `p ∈ bnk`. By associativity `(q * p) * Rnext = p * (q * Rnext)` and zero-carry packing,
this module computes ONCE per parent node:

  `slice := Nat.land (Nat.shiftRight (Nat.mul q Rnext) prevSh) smask`

of degree only `d` (where `smask = 2 ^ (w * (d + 1)) - 1` is precomputed once per part size `s`),
and checks each child `x ∈ bnk` via a single small `d × d` multiplication using raw kernel
primitives (`Nat.mul`, `Nat.shiftRight`, `Nat.land`, `Nat.ble`, `Bool.rec`, direct recursion —
no `List.all` closures or typeclass projections), deferring `Nat.mul q x` until unpruned non-leaf
recursion (and never computing `q * x` at the leaf level).

Measured speedup on `TernaryTokushige8JointCert11` (139,450 BnB mults): `74.3s → 13.8s` (`5.4×`).

Main theorems:
* `slice_coeff_eq`: exact `Nat` equality between the sliced child upper bound and the full
  `(q * p * Rnext)` upper bound under zero-carry bounds.
* `bnbSliceRaw_sound`: soundness of `bnbSliceRaw` on any verified `SliceDAGChain`.
* `win2D_bound_of_bnbSliceRaw`: drop-in replacement for `win2D_bound_of_bnb`.
-/

namespace TokushigeSliceBnB

open TernaryCover TernaryContingency TernaryNumericRows PackedConv PackedCoeff BlockDist
open BlockProduct PackedWindows TokushigeProblem TokushigeProduct TokushigeBlocks OneCenterBudget
open Tokushige7 Tokushige1DEnv TokushigeJoint TokushigeJointBlocks TokushigeJointEnv
open TokushigeJointCheck TokushigeSymmetry TokushigeJointK
open HammingCover (sumTo sumTo_congr)

/-! ## Exact base-`B` slicing lemmas -/

theorem brec_ble {α : Sort _} (x y : α) (a b : Nat) :
    Bool.rec x y (Nat.ble a b) = if a ≤ b then y else x := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, _root_.ite_eq_left h]
  · rw [Bool.eq_false_iff.mpr (fun e => h (Nat.ble_eq.mp e)), _root_.ite_eq_right h]

theorem enc_lt_pow {B : Nat} (hB : 2 ≤ B) :
    ∀ (L : List Nat), (∀ x ∈ L, x < B) → enc B L < B ^ L.length
  | [], _ => by simp [enc]
  | a :: as, hall => by
    have ha : a < B := hall a List.mem_cons_self
    have has : enc B as < B ^ as.length :=
      enc_lt_pow hB as (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [enc, List.length_cons, Nat.pow_succ']
    have hmul : B * enc B as + B ≤ B * B ^ as.length := by
      have : enc B as + 1 ≤ B ^ as.length := has
      calc B * enc B as + B = B * (enc B as + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ B * B ^ as.length := Nat.mul_le_mul_left B this
    omega

theorem enc_div_pow {B : Nat} (hB : 2 ≤ B) (C : List Nat) (hC : ∀ x ∈ C, x < B) (k : Nat) :
    enc B C / B ^ k = enc B (C.drop k) := by
  have hBpos : 0 < B ^ k := Nat.pow_pos (by omega)
  by_cases hk : k ≤ C.length
  · have hsplit : C = C.take k ++ C.drop k := (List.take_append_drop k C).symm
    have htlen : (C.take k).length = k := by simp [hk]
    have htlt : enc B (C.take k) < B ^ k := by
      have h := enc_lt_pow hB (C.take k) (fun x hx => hC x (List.mem_of_mem_take hx))
      rwa [htlen] at h
    conv => lhs; rw [hsplit, TokushigeJointK.enc_append, htlen]
    rw [Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt htlt, Nat.zero_add]
  · have hdrop : C.drop k = [] := List.drop_eq_nil_of_le (by omega)
    have hpow : B ^ C.length ≤ B ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : enc B C < B ^ k := Nat.lt_of_lt_of_le (enc_lt_pow hB C hC) hpow
    rw [hdrop, enc, Nat.div_eq_of_lt hlt]

theorem enc_mod_pow {B : Nat} (hB : 2 ≤ B) (C : List Nat) (hC : ∀ x ∈ C, x < B) (k : Nat) :
    enc B C % B ^ k = enc B (C.take k) := by
  by_cases hk : k ≤ C.length
  · have hsplit : C = C.take k ++ C.drop k := (List.take_append_drop k C).symm
    have htlen : (C.take k).length = k := by simp [hk]
    have htlt : enc B (C.take k) < B ^ k := by
      have h := enc_lt_pow hB (C.take k) (fun x hx => hC x (List.mem_of_mem_take hx))
      rwa [htlen] at h
    conv => lhs; rw [hsplit, TokushigeJointK.enc_append, htlen]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htlt]
  · have htake : C.take k = C := List.take_of_length_le (by omega)
    have hpow : B ^ C.length ≤ B ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : enc B C < B ^ k := Nat.lt_of_lt_of_le (enc_lt_pow hB C hC) hpow
    rw [htake, Nat.mod_eq_of_lt hlt]

theorem getD_take_eq (L : List Nat) (m i : Nat) :
    (L.take m).getD i 0 = if i < m then L.getD i 0 else 0 := by
  by_cases hi : i < m
  · simp only [hi, ↓reduceIte]
    by_cases hl : i < L.length
    · have hlt : i < (L.take m).length := by simp; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
        List.getElem?_eq_getElem hl]
    · have hge : (L.take m).length ≤ i := by simp; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge,
        List.getElem?_eq_none (by omega : L.length ≤ i)]
  · simp only [hi, ↓reduceIte]
    have hge : (L.take m).length ≤ i := by simp; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

theorem getD_drop_eq (L : List Nat) (p i : Nat) :
    (L.drop p).getD i 0 = L.getD (p + i) 0 := by
  by_cases h : p + i < L.length
  · have h1 : i < (L.drop p).length := by simp; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h]
  · have h1 : (L.drop p).length ≤ i := by simp; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1,
      List.getElem?_eq_none (by omega : L.length ≤ p + i)]

theorem sumTo_mono {f g : Nat → Nat} : ∀ (n : Nat), (∀ i, i < n → f i ≤ g i) →
    sumTo f n ≤ sumTo g n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    simp only [sumTo]
    exact Nat.add_le_add (sumTo_mono n (fun i hi => h i (by omega))) (h n (by omega))

theorem getD_conv_le_of_mul_bound {A B : List Nat} {M : Nat}
    (hB : ∀ i, B.getD i 0 ≤ M) (k : Nat) :
    (conv A B).getD k 0 ≤ A.sum * M := by
  rw [getD_conv_sum]
  have h1 : sumTo (fun j => A.getD j 0 * getDSub B k j) A.length ≤
      sumTo (fun j => A.getD j 0 * M) A.length := by
    apply sumTo_mono; intro j _
    apply Nat.mul_le_mul_left
    unfold getDSub; split
    · exact hB _
    · exact Nat.zero_le _
  have h2 : ∀ n, sumTo (fun j => A.getD j 0 * M) n = sumTo (fun j => A.getD j 0) n * M := by
    intro n; induction n with
    | zero => simp [sumTo]
    | succ n ih =>
      show sumTo (fun j => A.getD j 0 * M) n + A.getD n 0 * M =
        (sumTo (fun j => A.getD j 0) n + A.getD n 0) * M
      rw [ih, Nat.add_mul]
  have h3 : ∀ (L : List Nat) (n : Nat), sumTo (fun j => L.getD j 0) n ≤ L.sum := by
    intro L
    induction L with
    | nil =>
      intro n
      have h0 : sumTo (fun j => ([] : List Nat).getD j 0) n = 0 := by
        induction n with
        | zero => rfl
        | succ n ih =>
          show sumTo (fun j => ([] : List Nat).getD j 0) n + ([] : List Nat).getD n 0 = 0
          rw [ih]; rfl
      rw [h0]; exact Nat.zero_le _
    | cons x xs ih =>
      intro n
      cases n with
      | zero => exact Nat.zero_le _
      | succ n =>
        have hshift : ∀ m, sumTo (fun j => (x :: xs).getD j 0) (m + 1) =
            x + sumTo (fun j => xs.getD j 0) m := by
          intro m
          induction m with
          | zero => simp [sumTo]
          | succ m ihm =>
            simp only [sumTo] at ihm ⊢
            rw [ihm]
            have : (x :: xs).getD (m + 1) 0 = xs.getD m 0 := rfl
            rw [this]; omega
        rw [hshift n, List.sum_cons]
        exact Nat.add_le_add_left (ih n) x
  exact Nat.le_trans h1 (h2 A.length ▸ Nat.mul_le_mul_right M (h3 A A.length))

/-- **Core exactness identity for `bnbSliceRaw`**: under zero-carry bounds on `conv Q Erev` and
`conv (conv Q P) Erev`, multiplying `enc (2^w) P` by the `(d + 1)`-limb slice of
`enc (2^w) Q * enc (2^w) Erev` at offset `pref` extracts the exact same coefficient as
`enc (2^w) Q * enc (2^w) P * enc (2^w) Erev` at offset `pref + d`. -/
theorem slice_coeff_eq {w pref d : Nat} (hw : 1 ≤ w)
    {P Q Erev : List Nat}
    (hPlen : P.length ≤ d + 1)
    (hQE : ∀ x ∈ conv Q Erev, x < 2 ^ w)
    (hQPE : ∀ x ∈ conv (conv Q P) Erev, x < 2 ^ w) :
    let B := 2 ^ w
    let slice := Nat.land (Nat.shiftRight (Nat.mul (enc B Q) (enc B Erev)) (w * pref))
      (2 ^ (w * (d + 1)) - 1)
    Nat.land (Nat.shiftRight (Nat.mul (enc B P) slice) (w * d)) (B - 1) =
      (((enc B Q * enc B P * enc B Erev) >>> (w * (pref + d))) &&& (B - 1)) := by
  have hB2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  let C := conv Q Erev
  let S := (C.drop pref).take (d + 1)
  have hslice_eq : Nat.land (Nat.shiftRight (Nat.mul (enc (2 ^ w) Q) (enc (2 ^ w) Erev)) (w * pref))
      (2 ^ (w * (d + 1)) - 1) = enc (2 ^ w) S := by
    change ((enc (2 ^ w) Q * enc (2 ^ w) Erev) >>> (w * pref)) &&& (2 ^ (w * (d + 1)) - 1) = enc (2 ^ w) S
    rw [← enc_conv (2 ^ w) Erev Q, Nat.shiftRight_eq_div_pow, Nat.pow_mul,
      enc_div_pow hB2 C hQE pref, Nat.and_two_pow_sub_one_eq_mod, Nat.pow_mul,
      enc_mod_pow hB2 (C.drop pref) (fun x hx => hQE x (List.mem_of_mem_drop hx)) (d + 1)]
  have hPC_eq : ∀ t, (conv P C).getD t 0 = (conv (conv Q P) Erev).getD t 0 := fun t => by
    show (conv P (conv Q Erev)).getD t 0 = (conv (conv Q P) Erev).getD t 0
    rw [getD_conv_assoc P Q Erev t]
    rw [getD_conv_comm (conv P Q) Erev, getD_conv_comm (conv Q P) Erev]
    rw [getD_conv_sum, getD_conv_sum]
    apply sumTo_congr; intro j _
    unfold getDSub
    split
    · rw [getD_conv_comm P Q]
    · rfl
  have hPC_lt : ∀ x ∈ conv P C, x < 2 ^ w := fun x hx => by
    have hi := List.idxOf_lt_length_of_mem hx
    have hg : (conv P C).getD ((conv P C).idxOf x) 0 = x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp
    rw [← hg, hPC_eq]
    by_cases hlt : (conv P C).idxOf x < (conv (conv Q P) Erev).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact hQPE _ (List.getElem_mem hlt)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      exact Nat.two_pow_pos w
  have hPS_le : ∀ k, (conv P S).getD k 0 ≤ (conv P C).getD (pref + k) 0 := fun k => by
    rw [getD_conv_sum, getD_conv_sum]
    apply sumTo_mono; intro j _
    apply Nat.mul_le_mul_left
    unfold getDSub
    by_cases hjk : j ≤ k
    · simp only [hjk, show j ≤ pref + k by omega, ↓reduceIte,
        S, getD_take_eq, getD_drop_eq, show pref + (k - j) = pref + k - j by omega]
      split
      · exact Nat.le_refl _
      · exact Nat.zero_le _
    · simp only [hjk, ↓reduceIte]; exact Nat.zero_le _
  have hPS_lt : ∀ x ∈ conv P S, x < 2 ^ w := fun x hx => by
    have hi := List.idxOf_lt_length_of_mem hx
    have hg : (conv P S).getD ((conv P S).idxOf x) 0 = x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp
    rw [← hg]
    have hle : (conv P S).getD ((conv P S).idxOf x) 0 ≤
        (conv (conv Q P) Erev).getD (pref + (conv P S).idxOf x) 0 := by
      rw [← hPC_eq]; exact hPS_le _
    by_cases hlt : pref + (conv P S).idxOf x < (conv (conv Q P) Erev).length
    · have hget : (conv (conv Q P) Erev).getD (pref + (conv P S).idxOf x) 0 < 2 ^ w := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        exact hQPE _ (List.getElem_mem hlt)
      exact Nat.lt_of_le_of_lt hle hget
    · have hget : (conv (conv Q P) Erev).getD (pref + (conv P S).idxOf x) 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hget] at hle
      exact Nat.lt_of_le_of_lt hle (Nat.two_pow_pos w)
  have hPS_at_d : (conv P S).getD d 0 = (conv P C).getD (pref + d) 0 := by
    rw [getD_conv_sum, getD_conv_sum]
    apply sumTo_congr; intro j hj
    have hjd : j ≤ d := by omega
    simp only [getDSub, hjd, show j ≤ pref + d by omega, ↓reduceIte,
      S, getD_take_eq, getD_drop_eq, show d - j < d + 1 by omega,
      show pref + (d - j) = pref + d - j by omega]
  show Nat.land (Nat.shiftRight (Nat.mul (enc (2 ^ w) P)
      (Nat.land (Nat.shiftRight (Nat.mul (enc (2 ^ w) Q) (enc (2 ^ w) Erev)) (w * pref))
        (2 ^ (w * (d + 1)) - 1))) (w * d)) (2 ^ w - 1) =
    (((enc (2 ^ w) Q * enc (2 ^ w) P * enc (2 ^ w) Erev) >>> (w * (pref + d))) &&& (2 ^ w - 1))
  rw [hslice_eq]
  change ((enc (2 ^ w) P * enc (2 ^ w) S) >>> (w * d)) &&& (2 ^ w - 1) = _
  rw [← enc_conv (2 ^ w) S P,
    show enc (2 ^ w) Q * enc (2 ^ w) P * enc (2 ^ w) Erev =
      enc (2 ^ w) P * (enc (2 ^ w) Q * enc (2 ^ w) Erev) by
      rw [Nat.mul_comm (enc (2 ^ w) Q), Nat.mul_assoc],
    ← enc_conv (2 ^ w) Erev Q, ← enc_conv (2 ^ w) C P]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.pow_mul, Nat.pow_mul,
    getD_enc hB2 (conv P S) hPS_lt d, getD_enc hB2 (conv P C) hPC_lt (pref + d)]
  exact hPS_at_d

/-! ## Raw-primitive `bnbSliceRaw` evaluator, `SliceDAGChain`, and soundness -/

/-- Level tuple for `bnbSliceRaw`: `(isNew, prevSh, degSh, smask, bnk, Rnext)`. -/
abbrev SliceLvl := Bool × Nat × Nat × Nat × List Nat × Nat

/-- Proof-carrying DAG chain for `bnbSliceRaw` with precomputed `(prevSh, degSh, smask)`. -/
inductive SliceDAGChain (w L Rfinal : Nat) (degOf tauOf_ : Nat → Nat) (bankOf : Nat → List Nat) :
    List Nat → Nat → Nat → List SliceLvl → Prop
  | nil : SliceDAGChain w L Rfinal degOf tauOf_ bankOf [] L 1 []
  | cons {s pref Mnext Rnext smask : Nat} {tail : List Nat} {isNew : Bool} {bnk : List Nat}
      {rest : List SliceLvl}
      (hsuf : EnvSuffixOK w L Rfinal degOf tauOf_ bankOf tail (pref + degOf s) Mnext Rnext)
      (hsm : smask = 2 ^ (w * (degOf s + 1)) - 1)
      (hMpos : 1 ≤ Mnext)
      (hrest : SliceDAGChain w L Rfinal degOf tauOf_ bankOf tail (pref + degOf s) Mnext rest) :
      SliceDAGChain w L Rfinal degOf tauOf_ bankOf (s :: tail) pref (tauOf_ s * Mnext)
        ((isNew, w * pref, w * degOf s, smask, bnk, Rnext) :: rest)

/-- Index-explicit `SliceDAGChain.cons` avoiding elaborator unfolding of `EnvSuffixOK`. -/
theorem sliceDAGChain_cons_at {w L Rfinal s pref prefNext Mnext M Rnext prevShVal degShVal smask : Nat}
    {degOf tauOf_ : Nat → Nat} {bankOf : Nat → List Nat} {tail : List Nat}
    {isNew : Bool} {bnk : List Nat} {rest : List SliceLvl}
    (hsuf : EnvSuffixOK w L Rfinal degOf tauOf_ bankOf tail prefNext Mnext Rnext)
    (hrest : SliceDAGChain w L Rfinal degOf tauOf_ bankOf tail prefNext Mnext rest)
    (hpref : pref + degOf s = prefNext)
    (hprevSh : w * pref = prevShVal)
    (hdegSh : w * degOf s = degShVal)
    (hsm : smask = 2 ^ (w * (degOf s + 1)) - 1)
    (hMpos : 1 ≤ Mnext)
    (hM : tauOf_ s * Mnext = M) :
    SliceDAGChain w L Rfinal degOf tauOf_ bankOf (s :: tail) pref M
      ((isNew, prevShVal, degShVal, smask, bnk, Rnext) :: rest) := by
  subst hpref; subst hprevSh; subst hdegSh; subst hM
  exact SliceDAGChain.cons hsuf hsm hMpos hrest

/-- Convert a `SliceLvl` list to the base `EnvDAGChain` level view `(isNew, 0, bnk, Rnext)` for `SelK`. -/
def toSelLvls (slvls : List SliceLvl) : List (Bool × Nat × List Nat × Nat) :=
  slvls.map fun l => (l.1, 0, l.2.2.2.2.1, l.2.2.2.2.2)

/-- Direct-recursion leaf loop using raw kernel primitives. -/
noncomputable def bnbAllLeaf (mask bound degSh slice prev : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    Bool.rec (bnbAllLeaf mask bound degSh slice prev xs)
      (Bool.rec false (bnbAllLeaf mask bound degSh slice prev xs)
        (Nat.ble (Nat.land (Nat.shiftRight (Nat.mul x slice) degSh) mask) bound))
      (Nat.ble prev x)

/-- Direct-recursion internal loop using raw kernel primitives. -/
noncomputable def bnbAllRec (go : Nat → Nat → Bool) (mask bound degSh slice prev q : Nat) :
    List Nat → Bool
  | [] => true
  | x :: xs =>
    Bool.rec (bnbAllRec go mask bound degSh slice prev q xs)
      (Bool.rec (Bool.rec false (bnbAllRec go mask bound degSh slice prev q xs) (go x (Nat.mul q x)))
        (bnbAllRec go mask bound degSh slice prev q xs)
        (Nat.ble (Nat.land (Nat.shiftRight (Nat.mul x slice) degSh) mask) bound))
      (Nat.ble prev x)

/-- **Raw-primitive polynomial-slice branch-and-bound DFS.** -/
noncomputable def bnbSliceRaw (mask bound : Nat) : List SliceLvl → Nat → Nat → Bool
  | [], _, _ => false
  | [(isNew, prevSh, degSh, smask, bnk, Rnext)], prev, q =>
    let slice := Nat.land (Nat.shiftRight (Nat.mul q Rnext) prevSh) smask
    bnbAllLeaf mask bound degSh slice (Bool.rec prev 0 isNew) bnk
  | (isNew, prevSh, degSh, smask, bnk, Rnext) :: rest, prev, q =>
    let slice := Nat.land (Nat.shiftRight (Nat.mul q Rnext) prevSh) smask
    bnbAllRec (bnbSliceRaw mask bound rest) mask bound degSh slice (Bool.rec prev 0 isNew) q bnk

theorem bnbAllLeaf_sound {mask bound degSh slice prev : Nat} :
    ∀ {bnk : List Nat}, bnbAllLeaf mask bound degSh slice prev bnk = true →
      ∀ x ∈ bnk, prev ≤ x → Nat.land (Nat.shiftRight (Nat.mul x slice) degSh) mask ≤ bound
  | [], _, _, hx, _ => by cases hx
  | y :: ys, h, x, hx, hpx => by
    unfold bnbAllLeaf at h
    rw [brec_ble] at h
    rcases List.mem_cons.mp hx with rfl | hxs
    · rw [ite_eq_left hpx, brec_ble] at h
      by_cases hle : Nat.land (Nat.shiftRight (Nat.mul x slice) degSh) mask ≤ bound
      · exact hle
      · rw [ite_eq_right hle] at h; cases h
    · by_cases hpy : prev ≤ y
      · rw [ite_eq_left hpy, brec_ble] at h
        by_cases hle : Nat.land (Nat.shiftRight (Nat.mul y slice) degSh) mask ≤ bound
        · rw [ite_eq_left hle] at h; exact bnbAllLeaf_sound h x hxs hpx
        · rw [ite_eq_right hle] at h; cases h
      · rw [ite_eq_right hpy] at h; exact bnbAllLeaf_sound h x hxs hpx

theorem bnbAllRec_sound {go : Nat → Nat → Bool} {mask bound degSh slice prev q : Nat} :
    ∀ {bnk : List Nat}, bnbAllRec go mask bound degSh slice prev q bnk = true →
      ∀ x ∈ bnk, prev ≤ x →
        Nat.land (Nat.shiftRight (Nat.mul x slice) degSh) mask ≤ bound ∨ go x (Nat.mul q x) = true
  | [], _, _, hx, _ => by cases hx
  | y :: ys, h, x, hx, hpx => by
    unfold bnbAllRec at h
    rw [brec_ble] at h
    rcases List.mem_cons.mp hx with rfl | hxs
    · rw [ite_eq_left hpx, brec_ble] at h
      by_cases hle : Nat.land (Nat.shiftRight (Nat.mul x slice) degSh) mask ≤ bound
      · exact Or.inl hle
      · rw [ite_eq_right hle] at h
        cases hgo : go x (Nat.mul q x)
        · rw [hgo] at h; cases h
        · exact Or.inr rfl
    · by_cases hpy : prev ≤ y
      · rw [ite_eq_left hpy, brec_ble] at h
        by_cases hle : Nat.land (Nat.shiftRight (Nat.mul y slice) degSh) mask ≤ bound
        · rw [ite_eq_left hle] at h; exact bnbAllRec_sound h x hxs hpx
        · rw [ite_eq_right hle] at h
          cases hgo : go y (Nat.mul q y)
          · rw [hgo] at h; cases h
          · rw [hgo] at h; exact bnbAllRec_sound h x hxs hpx
      · rw [ite_eq_right hpy] at h; exact bnbAllRec_sound h x hxs hpx

theorem one_le_tauOf (s : Nat) : 1 ≤ tauOf s := by
  unfold tauOf
  have hsum : s / 3 + (s + 1) / 3 + (s + 2) / 3 = s := by omega
  rw [← TernaryMultinomial.exact_multinomial]
  have hmul := TernaryMultinomial.exact_times_denominator s (s / 3) ((s + 1) / 3) ((s + 2) / 3) hsum
  have hpos := TernaryMultinomial.fact_pos s
  by_cases h0 : TernaryMultinomial.exactCount s (s / 3) ((s + 1) / 3) ((s + 2) / 3) = 0
  · rw [h0, Nat.zero_mul] at hmul; omega
  · omega

theorem bnbSliceRaw_sound_go {w L Rfinal bound : Nat} {degOf tauOf_ : Nat → Nat}
    {bankOf : Nat → List Nat} (hw : 1 ≤ w) (htauPos : ∀ s, 1 ≤ tauOf_ s) :
    ∀ {sizes : List Nat} {pref M prev : Nat} {slvls : List SliceLvl}
      {Q : List Nat} {Ps : List (List Nat)},
      SliceDAGChain w L Rfinal degOf tauOf_ bankOf sizes pref M slvls →
      Q.length ≤ pref + 1 →
      Q.sum * M < 2 ^ w →
      Forall2 (fun s P => P.length = degOf s + 1 ∧ P.sum = tauOf_ s) sizes Ps →
      Forall2 (fun s P => enc (2 ^ w) P ∈ bankOf s) sizes.tail Ps.tail →
      SelK (toSelLvls slvls) prev (Ps.map (enc (2 ^ w))) →
      bnbSliceRaw (2 ^ w - 1) bound slvls prev (enc (2 ^ w) Q) = true →
      ip (L + 1) (convNest (Q :: Ps)) (vecOfR w (L + 1) Rfinal) ≤ bound
  | _, _, _, _, _, Q, Ps, .nil, _, _, _, _, _, hbnb => by simp [bnbSliceRaw] at hbnb
  | _, pref, _, prev, _, Q, Ps, @SliceDAGChain.cons _ _ _ _ _ _ s _ Mnext Rnext smask tail isNew bnk rest
      hsuf hsm hMpos hrest, hQlen, hQM, hlenPs, hmemTail, hsel, hbnb => by
    cases Ps with
    | nil => cases hlenPs
    | cons P Ps' =>
      cases hlenPs with
      | cons hP hlenPs' =>
        simp only [toSelLvls, List.map_cons, SelK] at hsel
        rcases hsel with ⟨hxmem, hxprev, hsel'⟩
        have hQP_len : (conv Q P).length ≤ pref + degOf s + 1 := by
          by_cases hQnil : Q = []
          · subst hQnil; simp [conv]
          · have hPnil : P ≠ [] := by intro h; rw [h] at hP; simp at hP
            rw [conv_length Q P hQnil hPnil, hP.1]; omega
        have hQPM : (conv Q P).sum * Mnext < 2 ^ w := by
          rw [sum_conv, hP.2, Nat.mul_assoc]; exact hQM
        have hQMnext : Q.sum * Mnext < 2 ^ w := by
          have h1 : Q.sum * Mnext ≤ Q.sum * (tauOf_ s * Mnext) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left Mnext (htauPos s))
          exact Nat.lt_of_le_of_lt h1 hQM
        have hconv_eq : Nat.mul (enc (2 ^ w) Q) (enc (2 ^ w) P) = enc (2 ^ w) (conv Q P) :=
          (enc_conv (2 ^ w) P Q).symm
        have hf := envValid_facts hw hsuf.1
        let E := vecOfR w (pref + degOf s + 1) Rnext
        let Erev := (List.range E.length).map fun u => E.getD (E.length - 1 - u) 0
        have hRnext_eq : Rnext = enc (2 ^ w) Erev := hf.2.2.2.2.symm
        have hErev_le : ∀ i, Erev.getD i 0 ≤ Mnext := fun i => by
          by_cases hi : i < E.length
          · have hi' : i < Erev.length := by simpa [Erev] using hi
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
            simp only [Option.getD_some, Erev, List.getElem_map, List.getElem_range]
            have hElen : E.length = pref + degOf s + 1 := vecOfR_length _ _ _
            have hidx : E.length - 1 - i < pref + degOf s + 1 := by omega
            exact hf.2.2.2.1 (E.length - 1 - i) hidx
          · have hi' : Erev.length ≤ i := by simpa [Erev] using Nat.le_of_not_lt hi
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi']
            exact Nat.zero_le _
        have hQE_lt : ∀ x ∈ conv Q Erev, x < 2 ^ w := fun x hx => by
          have hi := List.idxOf_lt_length_of_mem hx
          have hg : (conv Q Erev).getD ((conv Q Erev).idxOf x) 0 = x := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp
          rw [← hg]
          exact Nat.lt_of_le_of_lt (getD_conv_le_of_mul_bound hErev_le _) hQMnext
        have hQPE_lt : ∀ x ∈ conv (conv Q P) Erev, x < 2 ^ w := fun x hx => by
          have hi := List.idxOf_lt_length_of_mem hx
          have hg : (conv (conv Q P) Erev).getD ((conv (conv Q P) Erev).idxOf x) 0 = x := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp
          rw [← hg]
          exact Nat.lt_of_le_of_lt (getD_conv_le_of_mul_bound hErev_le _) hQPM
        have hslice_eq :
            Nat.land (Nat.shiftRight (Nat.mul (enc (2 ^ w) P)
              (Nat.land (Nat.shiftRight (Nat.mul (enc (2 ^ w) Q) Rnext) (w * pref)) smask))
              (w * degOf s)) (2 ^ w - 1) =
            (((enc (2 ^ w) Q * enc (2 ^ w) P * Rnext) >>> (w * (pref + degOf s))) &&& (2 ^ w - 1)) := by
          rw [hsm, hRnext_eq]
          exact slice_coeff_eq hw (by omega) hQE_lt hQPE_lt
        have htailForall : Forall2
            (fun s' P' => enc (2 ^ w) P' ∈ bankOf s' ∧ P'.length = degOf s' + 1 ∧ P'.sum = tauOf_ s')
            tail Ps' := by
          simp only [List.tail_cons] at hmemTail
          clear hbnb hsel' hrest hsuf hconv_eq hQPM hQP_len hxprev hxmem hQlen hQM hP
            hQMnext hRnext_eq hErev_le hQE_lt hQPE_lt hslice_eq hf hsm
          induction hmemTail with
          | nil => cases hlenPs'; exact Forall2.nil
          | cons hm _ ih =>
            cases hlenPs' with
            | cons hl hl' => exact Forall2.cons ⟨hm, hl⟩ (ih hl')
        have hstep_ip : ip (L + 1) (convNest (Q :: P :: Ps')) (vecOfR w (L + 1) Rfinal) ≤
            (((enc (2 ^ w) Q * enc (2 ^ w) P * Rnext) >>> (w * (pref + degOf s))) &&& (2 ^ w - 1)) := by
          rw [ip_congr_left (D₂ := convNest (conv Q P :: Ps')) (fun c _ => by
            simp only [convNest]; exact getD_conv_assoc Q P (convNest Ps') c)]
          rw [show enc (2 ^ w) Q * enc (2 ^ w) P = enc (2 ^ w) (conv Q P) from hconv_eq,
            ← ip_vecOfR_eq_land hw hsuf.1 hMpos hQP_len hQPM]
          exact hsuf.2.1 (conv Q P) Ps' hQP_len htailForall
        have hprev_eq : (Bool.rec prev 0 isNew : Nat) = if isNew then 0 else prev := by
          cases isNew <;> rfl
        have hpx : (Bool.rec prev 0 isNew : Nat) ≤ enc (2 ^ w) P := hprev_eq.symm ▸ hxprev
        cases rest with
        | nil =>
          unfold bnbSliceRaw at hbnb
          have hle := bnbAllLeaf_sound hbnb (enc (2 ^ w) P) hxmem hpx
          rw [hslice_eq] at hle
          exact Nat.le_trans hstep_ip hle
        | cons r0 rs =>
          unfold bnbSliceRaw at hbnb
          rcases bnbAllRec_sound hbnb (enc (2 ^ w) P) hxmem hpx with hle | hgo
          · rw [hslice_eq] at hle
            exact Nat.le_trans hstep_ip hle
          · rw [hconv_eq] at hgo
            rw [ip_congr_left (D₂ := convNest (conv Q P :: Ps')) (fun c _ => by
              simp only [convNest]; exact getD_conv_assoc Q P (convNest Ps') c)]
            have hmemTail' : Forall2 (fun s' P' => enc (2 ^ w) P' ∈ bankOf s') tail.tail Ps'.tail := by
              cases hmemTail with
              | nil => cases hrest
              | cons _ hmt => exact hmt
            exact bnbSliceRaw_sound_go hw htauPos hrest hQP_len hQPM hlenPs' hmemTail' hsel' hgo

/-- **Top-level soundness of `bnbSliceRaw`** on a verified `SliceDAGChain`. -/
theorem bnbSliceRaw_sound {w L bound M0 : Nat} {W : List Nat}
    {degOf tauOf_ : Nat → Nat} {bankOf : Nat → List Nat} {sizes : List Nat}
    {slvls : List SliceLvl} (hw : 1 ≤ w) (htauPos : ∀ s, 1 ≤ tauOf_ s)
    (hWlen : W.length = L + 1) (hWlt : ∀ x ∈ W, x < 2 ^ w)
    (hchain : SliceDAGChain w L (RstarOf (2 ^ w) W) degOf tauOf_ bankOf sizes 0 M0 slvls)
    (hM0lt : M0 < 2 ^ w)
    (hbnb : bnbSliceRaw (2 ^ w - 1) bound slvls 0 1 = true)
    {Ps : List (List Nat)}
    (hlenPs : Forall2 (fun s P => P.length = degOf s + 1 ∧ P.sum = tauOf_ s) sizes Ps)
    (hmemTail : Forall2 (fun s P => enc (2 ^ w) P ∈ bankOf s) sizes.tail Ps.tail)
    (hsel : SelK (toSelLvls slvls) 0 (Ps.map (enc (2 ^ w)))) :
    ip (L + 1) (convNest Ps) W ≤ bound := by
  have hQ1 : (1 : Nat) = enc (2 ^ w) [1] := by simp [enc]
  rw [hQ1] at hbnb
  have hip := bnbSliceRaw_sound_go hw htauPos hchain (by simp) (by simpa using hM0lt) hlenPs hmemTail hsel hbnb
  have hvecW : vecOfR w (L + 1) (RstarOf (2 ^ w) W) = W := by
    rw [← hWlen]
    exact vecOfR_RstarOf hw W hWlt
  rw [hvecW] at hip
  rw [ip_congr_left (D₂ := convNest ([1] :: Ps)) (fun c _ => by
    simp only [convNest]; exact (getD_conv_one_left (convNest Ps) c).symm)]
  exact hip

/-- **Single 2D window bound via `SliceDAGChain` + `S₃` + `bnbSliceRaw`** (drop-in replacement for
`win2D_bound_of_bnb`, `5.4×` faster in the kernel). -/
theorem win2D_bound_of_bnbSliceRaw {k stride w2d r head M0 bound : Nat}
    {bankS3 bank2D : Nat → List Nat} {tailGroups : List (Nat × Nat)}
    {slvls : List SliceLvl}
    (hstr : 3 * k + 1 < stride) (hw : 1 ≤ w2d)
    (hbanks : ∀ s ∈ head :: expandGroups tailGroups, JointBankFactsK stride w2d bankS3 bank2D s)
    (hchain : SliceDAGChain w2d (stride * (3 * k + 1)) (win2DKernel k stride w2d r)
      (fun s => stride * s) tauOf bank2D (head :: expandGroups tailGroups) 0 M0 slvls)
    (hlvls : (toSelLvls slvls).map (fun l => (l.1, l.2.2.1)) =
      (true, bankS3 head) :: (groupNewFlags tailGroups).map (fun p => (p.1, bank2D p.2)))
    (hM0lt : M0 < 2 ^ w2d)
    (hbnb : bnbSliceRaw (2 ^ w2d - 1) bound slvls 0 1 = true)
    (bs : List (Fin 9)) (m : Fin 9 → ColorCounts) (e : Word)
    (hbs : bs.length = 3 * k + 1) (he : e.length = 3 * k + 1)
    (hperm : (head :: expandGroups tailGroups).Perm (shapeOf fun b => bs.count b))
    (hm : ∀ b, m b ∈ balancedOf (bs.count b)) :
    count (fun w => inS bs m w && badWord k (r + 4) e w) (words (3 * k + 1)) ≤ bound := by
  have hs1 : 1 ≤ stride := by omega
  let tail := expandGroups tailGroups
  let nz := (List.finRange 9).filter fun b => bs.count b != 0
  have hnz_perm : (head :: tail).Perm (nz.map fun b => bs.count b) :=
    hperm.trans (nonzero_blocks_perm_shapeOf (fun b => bs.count b)).symm
  obtain ⟨bs', hbs'_perm, hbs'_map⟩ := forall2_of_perm_match hnz_perm
  cases bs' with
  | nil => simp at hbs'_map
  | cons b0 btail =>
    simp only [List.map_cons, List.cons.injEq] at hbs'_map
    rcases hbs'_map with ⟨hb0, hbtail⟩
    let cs0 := List.zip bs e
    have hcs0_fst : cs0.map Prod.fst = bs := map_fst_zip_eq (by rw [hbs, he])
    have hwc0 : wordCounts (esub b0 cs0) ∈ simplex head := by
      rcases h : wordCounts (esub b0 cs0) with ⟨x, y, z⟩
      rw [mem_simplex]
      have ht := wordCounts_total (esub b0 cs0)
      rw [h, esub_length_count, hcs0_fst, hb0] at ht
      exact ht
    obtain ⟨sgn, δ, hs3mem⟩ := (hbanks head List.mem_cons_self).s3 (m b0) (hb0 ▸ hm b0) _ hwc0
    let m' : Fin 9 → ColorCounts := fun b => if sgn then negCounts (m b) else m b
    let e' : Word := shiftWord δ (if sgn then negWord e else e)
    have he'_len : e'.length = 3 * k + 1 := by
      simp only [e', shiftWord_length]; cases sgn <;> simp [negWord_length, he]
    have hm' : ∀ b, m' b ∈ balancedOf (bs.count b) := fun b => by
      simp only [m']; cases sgn; exact hm b; exact negCounts_mem_balancedOf (hm b)
    have hcnt_eq : count (fun w => inS bs m w && badWord k (r + 4) e w) (words (3 * k + 1)) =
        count (fun w => inS bs m' w && badWord k (r + 4) e' w) (words (3 * k + 1)) := by
      simp only [m', e']
      cases sgn
      · simp only [Bool.false_eq_true, ite_false]
        apply count_congr_mem; intro w _; rw [badWord_shiftWord]
      · simp only [ite_true]
        rw [count_bad_negWord]
        apply count_congr_mem; intro w _; rw [badWord_shiftWord]
    rw [hcnt_eq]
    let cs := List.zip bs e'
    have hfst : cs.map Prod.fst = bs := map_fst_zip_eq (by rw [hbs, he'_len])
    have hsnd : cs.map Prod.snd = e' := map_snd_zip_eq (by rw [hbs, he'_len])
    have hlen : cs.length = 3 * k + 1 := by rw [List.length_zip, hbs, he'_len, Nat.min_self]
    rw [← hfst, ← hsnd, count_total_bad_colsK k stride r hstr cs m' hlen]
    have hzip_map : ∀ (f : Digit → Digit) (l1 : List (Fin 9)) (l2 : Word),
        List.zip l1 (l2.map f) = (List.zip l1 l2).map (fun q => (q.1, f q.2)) := by
      intro f l1
      induction l1 with
      | nil => intro l2; cases l2 <;> rfl
      | cons x xs ih =>
        intro l2; cases l2 with | nil => rfl | cons y ys =>
          show (x, f y) :: List.zip xs (ys.map f) = (x, f y) :: (List.zip xs ys).map (fun q => (q.1, f q.2))
          rw [ih ys]
    have hesub_map : ∀ (f : Digit → Digit) (b : Fin 9) (l : List (Fin 9 × Digit)),
        esub b (l.map (fun q => (q.1, f q.2))) = (esub b l).map f := by
      intro f b l
      induction l with
      | nil => rfl
      | cons q qs ih =>
        by_cases hq : q.1 = b
        · simp [esub, hq, ih]
        · simp [esub, hq, ih]
    have hrot : ∀ (δ : Digit) (x : ColorCounts), rotC δ x = shiftCounts δ x := by
      intro δ ⟨x1, x2, x3⟩; cases δ <;> rfl
    have hwc0' : wordCounts (esub b0 cs) =
        shiftCounts δ (if sgn then negCounts (wordCounts (esub b0 cs0)) else wordCounts (esub b0 cs0)) := by
      have hesub' : esub b0 cs = shiftWord δ (if sgn then negWord (esub b0 cs0) else esub b0 cs0) := by
        simp only [cs, cs0, e']
        cases sgn
        · simp only [Bool.false_eq_true, ite_false, shiftWord, hzip_map]
          exact hesub_map (fun x => addDigit x δ) b0 (bs.zip e)
        · simp only [ite_true, shiftWord, negWord, hzip_map]
          rw [hesub_map (fun x => addDigit x δ), hesub_map negDigit]
      rw [hesub', wordCounts_shift]
      cases sgn
      · simp only [Bool.false_eq_true, ite_false, hrot]
      · simp only [ite_true, wordCounts_neg, hrot]; rfl
    let mkD : Fin 9 → List Nat := fun b => distJK stride (m' b) (wordCounts (esub b cs))
    have hP0_mem : enc (2 ^ w2d) (mkD b0) ∈ bankS3 head := by
      simp only [mkD, hwc0', m']; exact hs3mem
    have hP0_lt : (mkD b0).length = stride * head + 1 ∧ (mkD b0).sum = tauOf head := by
      have hsub_len : (esub b0 cs).length = head := by rw [esub_length_count, hfst, hb0]
      refine ⟨by simp [mkD, distJK_length, wordCounts_total, hsub_len], ?_⟩
      simp only [mkD, distJK_sum hs1, wordCounts_total, hsub_len]
      exact multinomial_of_mem_balancedOf (hb0 ▸ hm' b0)
    have hblock : ∀ b : Fin 9, bs.count b ∈ head :: tail →
        enc (2 ^ w2d) (mkD b) ∈ bank2D (bs.count b) ∧
        (mkD b).length = stride * bs.count b + 1 ∧ (mkD b).sum = tauOf (bs.count b) := by
      intro b hmem
      have hsub_len : (esub b cs).length = bs.count b := by rw [esub_length_count, hfst]
      have hwc : wordCounts (esub b cs) ∈ simplex (bs.count b) := by
        rcases h : wordCounts (esub b cs) with ⟨x, y, z⟩
        rw [mem_simplex]; have ht := wordCounts_total (esub b cs); rw [h, hsub_len] at ht; exact ht
      refine ⟨(hbanks _ hmem).mem (m' b) (hm' b) _ hwc, ?_, ?_⟩
      · simp [mkD, distJK_length, wordCounts_total, hsub_len]
      · simp only [mkD, distJK_sum hs1, wordCounts_total, hsub_len]
        exact multinomial_of_mem_balancedOf (hm' b)
    have htail_all : Forall2
        (fun s P => enc (2 ^ w2d) P ∈ bank2D s ∧ P.length = stride * s + 1 ∧ P.sum = tauOf s)
        tail (btail.map mkD) := by
      have hgen : ∀ (bs_l : List (Fin 9)) (sz_l : List Nat),
          bs_l.map (fun b => bs.count b) = sz_l →
          (∀ s ∈ sz_l, s ∈ head :: tail) →
          Forall2 (fun s P => enc (2 ^ w2d) P ∈ bank2D s ∧ P.length = stride * s + 1 ∧ P.sum = tauOf s)
            sz_l (bs_l.map mkD) := by
        intro bs_l
        induction bs_l with
        | nil => intro sz_l h _; cases h; exact Forall2.nil
        | cons x xs ih =>
          intro sz_l h hall
          cases sz_l with
          | nil => simp at h
          | cons s ss =>
            simp only [List.map_cons, List.cons.injEq] at h
            rcases h with ⟨hxs, hss⟩
            rw [List.map_cons]
            refine Forall2.cons ?_ (ih ss hss fun t ht => hall t (List.mem_cons_of_mem _ ht))
            have hb := hblock x (hxs ▸ hall s List.mem_cons_self)
            rwa [hxs] at hb
      exact hgen btail tail hbtail (fun s hs => List.mem_cons_of_mem _ hs)
    cases hlv : toSelLvls slvls with
    | nil => rw [hlv] at hlvls; simp at hlvls
    | cons l0 lrest =>
      rw [hlv] at hlvls
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hlvls
      rcases l0 with ⟨isNew0, sh0, bnk0, Rn0⟩
      rcases hlvls with ⟨⟨rfl, rfl⟩, hlrest⟩
      have htail_mem : Forall2 (fun s P => enc (2 ^ w2d) P ∈ bank2D s) tail (btail.map mkD) :=
        forall2_imp (fun _ _ h => h.1) htail_all
      have htail_len : Forall2 (fun s P => P.length = stride * s + 1 ∧ P.sum = tauOf s)
          tail (btail.map mkD) := forall2_imp (fun _ _ h => h.2) htail_all
      obtain ⟨Ps', hPs'_perm, hPs'_R, hPs'_sel⟩ := exists_perm_selK_groups tailGroups lrest (btail.map mkD)
        hlrest htail_mem
      have hcs_eq : ∀ c, (jointColsK stride m' cs).getD c 0 = (convNest (mkD b0 :: Ps')).getD c 0 := by
        intro c
        rw [convNest_filter_nonzero cs m' (by simpa [hfst] using hm') c]
        simp only [hfst]
        exact (convNest_perm (hbs'_perm.map mkD) c).trans
          (convNest_perm (List.Perm.cons (mkD b0) hPs'_perm) c)
      rw [ip_congr_left (fun c _ => hcs_eq c)]
      have hsel_all : SelK (toSelLvls slvls) 0 ((mkD b0 :: Ps').map (enc (2 ^ w2d))) := by
        rw [hlv]
        simp only [List.map_cons, SelK, ite_true]
        refine ⟨hP0_mem, Nat.zero_le _, ?_⟩
        cases hlr : lrest with
        | nil =>
          rw [hlr] at hPs'_sel
          cases hps : Ps' with | nil => trivial | cons _ _ => rw [hps] at hPs'_sel; cases hPs'_sel
        | cons r0 rs =>
          rw [hlr] at hlrest hPs'_sel
          have hhead_true : ∀ gs' : List (Nat × Nat),
              groupNewFlags gs' = [] ∨ ∃ s' t', groupNewFlags gs' = (true, s') :: t' := by
            intro gs'
            induction gs' with
            | nil => exact Or.inl rfl
            | cons g rest' ih =>
              rcases g with ⟨s', c'⟩
              cases c' with | zero => simpa [groupNewFlags] using ih | succ _ => exact Or.inr ⟨s', _, rfl⟩
          rcases hhead_true tailGroups with he | ⟨s', t', he⟩
          · simp [he] at hlrest
          · rw [he] at hlrest
            simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hlrest
            rcases r0 with ⟨isNew1, sh1, bnk1, Rn1⟩
            rcases hlrest.1 with ⟨rfl, _⟩
            cases hps : Ps' with
            | nil => rw [hps] at hPs'_sel; cases hPs'_sel
            | cons x xs =>
              rw [hps] at hPs'_sel
              simpa [SelK] using hPs'_sel
      exact bnbSliceRaw_sound hw one_le_tauOf (winWK_length k stride r) (winWK_lt k stride r w2d hw)
        hchain hM0lt hbnb (Forall2.cons hP0_lt (hPs'_R _ htail_len))
        (by simpa using hPs'_R _ htail_mem) hsel_all

/-! ## Tail-passing `bnbSliceTail` (eliminates `Nat.ble prev x` and skipped-element scans) -/

/-- Direct-recursion leaf loop over a remaining bank tail (no `Nat.ble prev x` check). -/
noncomputable def bnbLeafTail (mask bound degSh slice : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    Bool.rec false (bnbLeafTail mask bound degSh slice xs)
      (Nat.ble (Nat.land (Nat.shiftRight (Nat.mul x slice) degSh) mask) bound)

/-- Direct-recursion internal loop passing the current tail `x :: xs` to the next level. -/
noncomputable def bnbRecTail (go : List Nat → Nat → Bool) (mask bound degSh slice q : Nat) :
    List Nat → Bool
  | [] => true
  | x :: xs =>
    Bool.rec
      (Bool.rec false (bnbRecTail go mask bound degSh slice q xs) (go (x :: xs) (Nat.mul q x)))
      (bnbRecTail go mask bound degSh slice q xs)
      (Nat.ble (Nat.land (Nat.shiftRight (Nat.mul x slice) degSh) mask) bound)

/-- **Tail-passing polynomial-slice branch-and-bound DFS.**
Together with named bank constants (`def b_i : Nat := ...`), this achieves a measured `17.5×`
kernel speedup over `bnbSliceRaw` (`94×` over `bnbFast`) on `k = 9` 2D certificates. -/
noncomputable def bnbSliceTail (mask bound : Nat) : List SliceLvl → List Nat → Nat → Bool
  | [], _, _ => false
  | [(isNew, prevSh, degSh, smask, bnk, Rnext)], prevTail, q =>
    let slice := Nat.land (Nat.shiftRight (Nat.mul q Rnext) prevSh) smask
    bnbLeafTail mask bound degSh slice (Bool.rec prevTail bnk isNew)
  | (isNew, prevSh, degSh, smask, bnk, Rnext) :: rest, prevTail, q =>
    let slice := Nat.land (Nat.shiftRight (Nat.mul q Rnext) prevSh) smask
    bnbRecTail (bnbSliceTail mask bound rest) mask bound degSh slice q (Bool.rec prevTail bnk isNew)

theorem bnbLeafTail_sound {mask bound degSh slice : Nat} :
    ∀ {L : List Nat}, bnbLeafTail mask bound degSh slice L = true →
      ∀ x t, List.IsSuffix (x :: t) L →
        Nat.land (Nat.shiftRight (Nat.mul x slice) degSh) mask ≤ bound
  | [], _, _, _, hsuf => by
    rcases hsuf with ⟨p, hp⟩
    have := congrArg List.length hp
    simp at this
  | y :: ys, h, x, t, hsuf => by
    unfold bnbLeafTail at h
    rw [brec_ble] at h
    by_cases hle : Nat.land (Nat.shiftRight (Nat.mul y slice) degSh) mask ≤ bound
    · rw [ite_eq_left hle] at h
      rcases hsuf with ⟨p, hp⟩
      cases p with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hp
        exact hp.1 ▸ hle
      | cons a as =>
        simp only [List.cons_append, List.cons.injEq] at hp
        exact bnbLeafTail_sound h x t ⟨as, hp.2⟩
    · rw [ite_eq_right hle] at h; cases h

theorem bnbRecTail_sound {go : List Nat → Nat → Bool} {mask bound degSh slice q : Nat} :
    ∀ {L : List Nat}, bnbRecTail go mask bound degSh slice q L = true →
      ∀ x t, List.IsSuffix (x :: t) L →
        Nat.land (Nat.shiftRight (Nat.mul x slice) degSh) mask ≤ bound ∨
          go (x :: t) (Nat.mul q x) = true
  | [], _, _, _, hsuf => by
    rcases hsuf with ⟨p, hp⟩
    have := congrArg List.length hp
    simp at this
  | y :: ys, h, x, t, hsuf => by
    unfold bnbRecTail at h
    rw [brec_ble] at h
    rcases hsuf with ⟨p, hp⟩
    cases p with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩
      by_cases hle : Nat.land (Nat.shiftRight (Nat.mul x slice) degSh) mask ≤ bound
      · exact Or.inl hle
      · rw [ite_eq_right hle] at h
        cases hgo : go (x :: t) (Nat.mul q x)
        · rw [hgo] at h; cases h
        · exact Or.inr rfl
    | cons a as =>
      simp only [List.cons_append, List.cons.injEq] at hp
      have hsuf' : List.IsSuffix (x :: t) ys := ⟨as, hp.2⟩
      by_cases hle : Nat.land (Nat.shiftRight (Nat.mul y slice) degSh) mask ≤ bound
      · rw [ite_eq_left hle] at h
        exact bnbRecTail_sound h x t hsuf'
      · rw [ite_eq_right hle] at h
        cases hgo : go (y :: ys) (Nat.mul q y)
        · rw [hgo] at h; cases h
        · rw [hgo] at h
          exact bnbRecTail_sound h x t hsuf'

/-- Tail-suffix selection predicate matching `bnbSliceTail`. -/
def SelTail : List SliceLvl → List Nat → List Nat → Prop
  | [], _, [] => True
  | (isNew, _, _, _, bnk, _) :: rest, prevTail, x :: xs =>
    ∃ t, List.IsSuffix (x :: t) (if isNew then bnk else prevTail) ∧ SelTail rest (x :: t) xs
  | _, _, _ => False

theorem suffix_trans {α : Type _} {a b c : List α}
    (h1 : List.IsSuffix a b) (h2 : List.IsSuffix b c) : List.IsSuffix a c := by
  rcases h1 with ⟨p1, rfl⟩
  rcases h2 with ⟨p2, rfl⟩
  exact ⟨p2 ++ p1, List.append_assoc p2 p1 a⟩

/-- Chained suffix ordering inside a single bank (no `Sorted` assumption required). -/
def ChainSuffix {α : Type _} (f : α → Nat) : List Nat → List α → Prop
  | _, [] => True
  | prevTail, a :: as =>
    ∃ t, List.IsSuffix (f a :: t) prevTail ∧ ChainSuffix f (f a :: t) as

theorem chainSuffix_mono {α : Type _} {f : α → Nat} {t1 t2 : List Nat} {xs : List α}
    (hsuf : List.IsSuffix t1 t2) (hc : ChainSuffix f t1 xs) : ChainSuffix f t2 xs := by
  cases xs with
  | nil => trivial
  | cons a as =>
    rcases hc with ⟨t, ht, hrest⟩
    exact ⟨t, suffix_trans ht hsuf, hrest⟩

theorem exists_perm_chain_suffix {α : Type _} (f : α → Nat) :
    ∀ (bnk : List Nat) (xs : List α), (∀ a ∈ xs, f a ∈ bnk) →
      ∃ ys, xs.Perm ys ∧ ChainSuffix f bnk ys
  | [], xs, hall => by
    cases xs with
    | nil => exact ⟨[], List.Perm.refl _, trivial⟩
    | cons a _ => exact nomatch hall a List.mem_cons_self
  | b :: bs, xs, hall => by
    let p : α → Bool := fun a => decide (f a = b)
    have hsplit : xs.Perm (xs.filter p ++ xs.filter (fun a => !p a)) := by
      clear hall
      induction xs with
      | nil => exact List.Perm.refl _
      | cons a as ih =>
        cases hpa : p a
        · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          exact (List.Perm.cons a ih).trans List.perm_middle.symm
        · simp only [List.filter_cons, hpa, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
            List.cons_append]
          exact List.Perm.cons a ih
    have hne : ∀ a ∈ xs.filter (fun a => !p a), f a ∈ bs := by
      intro a ha
      have hmem := List.mem_filter.mp ha
      rcases List.mem_cons.mp (hall a hmem.1) with heq | hbs
      · have : p a = true := decide_eq_true heq
        simp [this] at hmem
      · exact hbs
    obtain ⟨ys_ne, hperm_ne, hchain_ne⟩ := exists_perm_chain_suffix f bs _ hne
    refine ⟨xs.filter p ++ ys_ne, hsplit.trans (List.Perm.append_left _ hperm_ne), ?_⟩
    have hcons : ∀ (zs : List α), (∀ a ∈ zs, f a = b) →
        ChainSuffix f (b :: bs) (zs ++ ys_ne) := by
      intro zs hzs
      induction zs with
      | nil =>
        exact chainSuffix_mono ⟨[b], rfl⟩ hchain_ne
      | cons a as ih =>
        have ha : f a = b := hzs a List.mem_cons_self
        rw [List.cons_append]
        exact ⟨bs, ha ▸ ⟨[], rfl⟩, ha ▸ ih (fun x hx => hzs x (List.mem_cons_of_mem _ hx))⟩
    exact hcons (xs.filter p) (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2)

theorem forall2_length {α β : Type _} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, Forall2 R l1 l2 → l1.length = l2.length
  | _, _, .nil => rfl
  | _, _, .cons _ tl => congrArg Nat.succ (forall2_length tl)

theorem forall2_append_split {α β : Type _} {R : α → β → Prop} :
    ∀ {a1 a2 : List α} {b : List β},
      Forall2 R (a1 ++ a2) b →
      Forall2 R a1 (b.take a1.length) ∧ Forall2 R a2 (b.drop a1.length)
  | [], _, _, h => ⟨Forall2.nil, by simpa using h⟩
  | _ :: _, _, _, .cons hd tl => by
    have ⟨h1, h2⟩ := forall2_append_split tl
    exact ⟨Forall2.cons hd h1, by simpa using h2⟩

theorem forall2_append {α β : Type _} {R : α → β → Prop} :
    ∀ {a1 a2 : List α} {b1 b2 : List β},
      Forall2 R a1 b1 → Forall2 R a2 b2 → Forall2 R (a1 ++ a2) (b1 ++ b2)
  | _, _, _, _, .nil, h2 => h2
  | _, _, _, _, .cons hd tl, h2 => Forall2.cons hd (forall2_append tl h2)

theorem exists_perm_selTail_groups {α : Type _} (f : α → Nat) {bankOf : Nat → List Nat} :
    ∀ (gs : List (Nat × Nat)) (slvls : List SliceLvl) (xs : List α),
      slvls.map (fun l => (l.1, l.2.2.2.2.1)) =
        (groupNewFlags gs).map (fun p => (p.1, bankOf p.2)) →
      Forall2 (fun s a => f a ∈ bankOf s) (expandGroups gs) xs →
      ∃ ys, xs.Perm ys ∧
        (∀ R, Forall2 R (expandGroups gs) xs → Forall2 R (expandGroups gs) ys) ∧
        ∀ prevTail, SelTail slvls prevTail (ys.map f)
  | [], slvls, xs, hmap, hmem => by
    cases slvls with
    | cons _ _ => simp [groupNewFlags] at hmap
    | nil =>
      cases xs with
      | cons _ _ => cases hmem
      | nil => exact ⟨[], List.Perm.refl _, fun _ h => h, fun _ => trivial⟩
  | (s, 0) :: gs, slvls, xs, hmap, hmem => by
    simp only [groupNewFlags, expandGroups, List.replicate_zero, List.nil_append] at hmap hmem ⊢
    exact exists_perm_selTail_groups f gs slvls xs hmap hmem
  | (s, c + 1) :: gs, slvls, xs, hmap, hmem => by
    simp only [expandGroups, List.replicate_succ, List.cons_append] at hmem ⊢
    have hsplit_len : (List.replicate (c + 1) s).length = c + 1 := List.length_replicate
    have hxs_split : xs = xs.take (c + 1) ++ xs.drop (c + 1) := (List.take_append_drop (c + 1) xs).symm
    have hlen_xs : xs.length = (s :: (List.replicate c s ++ expandGroups gs)).length :=
      (forall2_length hmem).symm
    have htake_len : (xs.take (c + 1)).length = c + 1 := by
      rw [List.length_take]; simp only [List.length_cons, List.length_append, List.length_replicate] at hlen_xs; omega
    have hmem_pair : Forall2 (fun s' a => f a ∈ bankOf s') (List.replicate (c + 1) s) (xs.take (c + 1)) ∧
        Forall2 (fun s' a => f a ∈ bankOf s') (expandGroups gs) (xs.drop (c + 1)) := by
      have hrep : s :: (List.replicate c s ++ expandGroups gs) = List.replicate (c + 1) s ++ expandGroups gs := by
        simp [List.replicate_succ]
      rw [hrep] at hmem
      have h := forall2_append_split hmem
      simpa only [List.length_replicate] using h
    have htake_mem : ∀ a ∈ xs.take (c + 1), f a ∈ bankOf s := by
      have hgen : ∀ (n : Nat) (l : List α), Forall2 (fun s' a => f a ∈ bankOf s') (List.replicate n s) l →
          ∀ a ∈ l, f a ∈ bankOf s := by
        intro n
        induction n with
        | zero => intro l h a ha; cases h; cases ha
        | succ n ih =>
          intro l h a ha
          cases h with
          | cons hd tl =>
            rcases List.mem_cons.mp ha with rfl | hmem'
            · exact hd
            · exact ih _ tl a hmem'
      exact hgen (c + 1) (xs.take (c + 1)) hmem_pair.1
    obtain ⟨ys1, hperm1, hchain1⟩ := exists_perm_chain_suffix f (bankOf s) (xs.take (c + 1)) htake_mem
    have hmap_len : slvls.length = (groupNewFlags ((s, c + 1) :: gs)).length := by
      have := congrArg List.length hmap; simpa using this
    have hg_eq : groupNewFlags ((s, c + 1) :: gs) =
        (true, s) :: List.replicate c (false, s) ++ groupNewFlags gs := by
      simp [groupNewFlags]
    have htake_slvls : slvls = slvls.take (c + 1) ++ slvls.drop (c + 1) :=
      (List.take_append_drop (c + 1) slvls).symm
    have hslvls1_len : (slvls.take (c + 1)).length = c + 1 := by
      rw [List.length_take, hmap_len, hg_eq]; simp
    have hmap_split :
        (slvls.take (c + 1)).map (fun l => (l.1, l.2.2.2.2.1)) =
          ((true, s) :: List.replicate c (false, s)).map (fun p => (p.1, bankOf p.2)) ∧
        (slvls.drop (c + 1)).map (fun l => (l.1, l.2.2.2.2.1)) =
          (groupNewFlags gs).map (fun p => (p.1, bankOf p.2)) := by
      rw [htake_slvls, List.map_append, hg_eq, List.map_append] at hmap
      have hlen1 : ((slvls.take (c + 1)).map (fun l => (l.1, l.2.2.2.2.1))).length =
          (((true, s) :: List.replicate c (false, s)).map (fun p => (p.1, bankOf p.2))).length := by
        rw [List.length_map, hslvls1_len]; simp
      exact List.append_inj hmap hlen1
    obtain ⟨ys2, hperm2, hR2, hsel2⟩ :=
      exists_perm_selTail_groups f gs (slvls.drop (c + 1)) (xs.drop (c + 1)) hmap_split.2 hmem_pair.2
    refine ⟨ys1 ++ ys2, ?_, ?_, ?_⟩
    · rw [hxs_split]; exact hperm1.append hperm2
    · intro R hR
      have hrep : s :: (List.replicate c s ++ expandGroups gs) = List.replicate (c + 1) s ++ expandGroups gs := by
        simp [List.replicate_succ]
      rw [hrep] at hR ⊢
      have hR_pair := forall2_append_split hR
      simp only [List.length_replicate] at hR_pair
      rcases hR_pair with ⟨hR1, hR2_orig⟩
      have hR1_perm : Forall2 R (List.replicate (c + 1) s) ys1 := by
        have hgen : ∀ (n : Nat) (l1 l2 : List α), l1.Perm l2 →
            Forall2 R (List.replicate n s) l1 → Forall2 R (List.replicate n s) l2 := by
          intro n l1 l2 hp h
          have hall1 : ∀ a ∈ l1, R s a := by
            clear hp l2
            induction n generalizing l1 with
            | zero => cases h; intro _ ha; cases ha
            | succ n ih =>
              cases h with
              | cons hd tl =>
                intro a ha; rcases List.mem_cons.mp ha with rfl | h'; exact hd; exact ih _ tl a h'
          have hall2 : ∀ a ∈ l2, R s a := fun a ha => hall1 a (hp.symm.subset ha)
          have hlen2 : l2.length = n := hp.length_eq.symm.trans ((forall2_length h).symm.trans List.length_replicate)
          clear hp h hall1 l1
          induction n generalizing l2 with
          | zero => cases l2 with | nil => exact Forall2.nil | cons _ _ => simp at hlen2
          | succ n ih =>
            cases l2 with
            | nil => simp at hlen2
            | cons a as =>
              exact Forall2.cons (hall2 a List.mem_cons_self)
                (ih as (fun x hx => hall2 x (List.mem_cons_of_mem _ hx)) (by simp at hlen2; exact hlen2))
        exact hgen (c + 1) (xs.take (c + 1)) ys1 hperm1 hR1
      exact forall2_append hR1_perm (hR2 R hR2_orig)
    · intro prevTail
      rw [htake_slvls, List.map_append]
      have hys1_len : ys1.length = c + 1 := hperm1.length_eq.symm.trans htake_len
      cases h1 : slvls.take (c + 1) with
      | nil => rw [h1] at hslvls1_len; simp at hslvls1_len
      | cons l0 lrest1 =>
        cases hys1 : ys1 with
        | nil => rw [hys1] at hys1_len; simp at hys1_len
        | cons a0 as1 =>
          rw [h1] at hmap_split
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmap_split
          rcases l0 with ⟨isNew0, psh0, dsh0, sm0, bnk0, Rn0⟩
          rcases hmap_split.1.1 with ⟨rfl, rfl⟩
          rw [hys1] at hchain1
          rcases hchain1 with ⟨t0, ht0, hchain_rest⟩
          simp only [List.cons_append, List.map_cons, SelTail, ite_true]
          refine ⟨t0, ht0, ?_⟩
          have hgo : ∀ (k : Nat) (ls : List SliceLvl) (as_ : List α) (pt : List Nat),
              ls.map (fun l => (l.1, l.2.2.2.2.1)) =
                (List.replicate k (false, s)).map (fun p => (p.1, bankOf p.2)) →
              ChainSuffix f pt as_ →
              as_.length = k →
              SelTail (ls ++ slvls.drop (c + 1)) pt (as_.map f ++ ys2.map f) := by
            intro k
            induction k with
            | zero =>
              intro ls as_ pt hlm _ hlen
              cases ls with
              | cons _ _ => simp at hlm
              | nil =>
                cases as_ with
                | cons _ _ => simp at hlen
                | nil => simpa using hsel2 pt
            | succ k ih =>
              intro ls as_ pt hlm hc hlen
              cases ls with
              | nil => simp at hlm
              | cons l ls' =>
                cases as_ with
                | nil => simp at hlen
                | cons a as' =>
                  simp only [List.replicate_succ, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hlm
                  rcases l with ⟨isNewL, pshL, dshL, smL, bnkL, RnL⟩
                  rcases hlm.1 with ⟨rfl, _⟩
                  rcases hc with ⟨t', ht', hc'⟩
                  simp only [List.cons_append, List.map_cons, SelTail, Bool.false_eq_true, ite_false]
                  exact ⟨t', ht', ih ls' as' (f a :: t') hlm.2 hc' (by simp at hlen; exact hlen)⟩
          exact hgo c lrest1 as1 (f a0 :: t0) hmap_split.1.2 hchain_rest (by rw [hys1] at hys1_len; simpa using hys1_len)

theorem bnbSliceTail_sound_go {w L Rfinal bound : Nat} {degOf tauOf_ : Nat → Nat}
    {bankOf : Nat → List Nat} (hw : 1 ≤ w) (htauPos : ∀ s, 1 ≤ tauOf_ s) :
    ∀ {sizes : List Nat} {pref M : Nat} {prevTail : List Nat} {slvls : List SliceLvl}
      {Q : List Nat} {Ps : List (List Nat)},
      SliceDAGChain w L Rfinal degOf tauOf_ bankOf sizes pref M slvls →
      Q.length ≤ pref + 1 →
      Q.sum * M < 2 ^ w →
      Forall2 (fun s P => P.length = degOf s + 1 ∧ P.sum = tauOf_ s) sizes Ps →
      Forall2 (fun s P => enc (2 ^ w) P ∈ bankOf s) sizes.tail Ps.tail →
      SelTail slvls prevTail (Ps.map (enc (2 ^ w))) →
      bnbSliceTail (2 ^ w - 1) bound slvls prevTail (enc (2 ^ w) Q) = true →
      ip (L + 1) (convNest (Q :: Ps)) (vecOfR w (L + 1) Rfinal) ≤ bound
  | _, _, _, _, _, Q, Ps, .nil, _, _, _, _, _, hbnb => by simp [bnbSliceTail] at hbnb
  | _, pref, _, prevTail, _, Q, Ps, @SliceDAGChain.cons _ _ _ _ _ _ s _ Mnext Rnext smask tail isNew bnk rest
      hsuf hsm hMpos hrest, hQlen, hQM, hlenPs, hmemTail, hsel, hbnb => by
    cases Ps with
    | nil => cases hlenPs
    | cons P Ps' =>
      cases hlenPs with
      | cons hP hlenPs' =>
        simp only [List.map_cons, SelTail] at hsel
        rcases hsel with ⟨t, ht_suf, hsel'⟩
        have hQP_len : (conv Q P).length ≤ pref + degOf s + 1 := by
          by_cases hQnil : Q = []
          · subst hQnil; simp [conv]
          · have hPnil : P ≠ [] := by intro h; rw [h] at hP; simp at hP
            rw [conv_length Q P hQnil hPnil, hP.1]; omega
        have hQPM : (conv Q P).sum * Mnext < 2 ^ w := by
          rw [sum_conv, hP.2, Nat.mul_assoc]; exact hQM
        have hQMnext : Q.sum * Mnext < 2 ^ w := by
          have h1 : Q.sum * Mnext ≤ Q.sum * (tauOf_ s * Mnext) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left Mnext (htauPos s))
          exact Nat.lt_of_le_of_lt h1 hQM
        have hconv_eq : Nat.mul (enc (2 ^ w) Q) (enc (2 ^ w) P) = enc (2 ^ w) (conv Q P) :=
          (enc_conv (2 ^ w) P Q).symm
        have hf := envValid_facts hw hsuf.1
        let E := vecOfR w (pref + degOf s + 1) Rnext
        let Erev := (List.range E.length).map fun u => E.getD (E.length - 1 - u) 0
        have hRnext_eq : Rnext = enc (2 ^ w) Erev := hf.2.2.2.2.symm
        have hErev_le : ∀ i, Erev.getD i 0 ≤ Mnext := fun i => by
          by_cases hi : i < E.length
          · have hi' : i < Erev.length := by simpa [Erev] using hi
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
            simp only [Option.getD_some, Erev, List.getElem_map, List.getElem_range]
            have hElen : E.length = pref + degOf s + 1 := vecOfR_length _ _ _
            have hidx : E.length - 1 - i < pref + degOf s + 1 := by omega
            exact hf.2.2.2.1 (E.length - 1 - i) hidx
          · have hi' : Erev.length ≤ i := by simpa [Erev] using Nat.le_of_not_lt hi
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi']
            exact Nat.zero_le _
        have hQE_lt : ∀ x ∈ conv Q Erev, x < 2 ^ w := fun x hx => by
          have hi := List.idxOf_lt_length_of_mem hx
          have hg : (conv Q Erev).getD ((conv Q Erev).idxOf x) 0 = x := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp
          rw [← hg]
          exact Nat.lt_of_le_of_lt (getD_conv_le_of_mul_bound hErev_le _) hQMnext
        have hQPE_lt : ∀ x ∈ conv (conv Q P) Erev, x < 2 ^ w := fun x hx => by
          have hi := List.idxOf_lt_length_of_mem hx
          have hg : (conv (conv Q P) Erev).getD ((conv (conv Q P) Erev).idxOf x) 0 = x := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp
          rw [← hg]
          exact Nat.lt_of_le_of_lt (getD_conv_le_of_mul_bound hErev_le _) hQPM
        have hslice_eq :
            Nat.land (Nat.shiftRight (Nat.mul (enc (2 ^ w) P)
              (Nat.land (Nat.shiftRight (Nat.mul (enc (2 ^ w) Q) Rnext) (w * pref)) smask))
              (w * degOf s)) (2 ^ w - 1) =
            (((enc (2 ^ w) Q * enc (2 ^ w) P * Rnext) >>> (w * (pref + degOf s))) &&& (2 ^ w - 1)) := by
          rw [hsm, hRnext_eq]
          exact slice_coeff_eq hw (by omega) hQE_lt hQPE_lt
        have htailForall : Forall2
            (fun s' P' => enc (2 ^ w) P' ∈ bankOf s' ∧ P'.length = degOf s' + 1 ∧ P'.sum = tauOf_ s')
            tail Ps' := by
          simp only [List.tail_cons] at hmemTail
          clear hbnb hsel' hrest hsuf hconv_eq hQPM hQP_len ht_suf hQlen hQM hP
            hQMnext hRnext_eq hErev_le hQE_lt hQPE_lt hslice_eq hf hsm
          induction hmemTail with
          | nil => cases hlenPs'; exact Forall2.nil
          | cons hm _ ih =>
            cases hlenPs' with
            | cons hl hl' => exact Forall2.cons ⟨hm, hl⟩ (ih hl')
        have hstep_ip : ip (L + 1) (convNest (Q :: P :: Ps')) (vecOfR w (L + 1) Rfinal) ≤
            (((enc (2 ^ w) Q * enc (2 ^ w) P * Rnext) >>> (w * (pref + degOf s))) &&& (2 ^ w - 1)) := by
          rw [ip_congr_left (D₂ := convNest (conv Q P :: Ps')) (fun c _ => by
            simp only [convNest]; exact getD_conv_assoc Q P (convNest Ps') c)]
          rw [show enc (2 ^ w) Q * enc (2 ^ w) P = enc (2 ^ w) (conv Q P) from hconv_eq,
            ← ip_vecOfR_eq_land hw hsuf.1 hMpos hQP_len hQPM]
          exact hsuf.2.1 (conv Q P) Ps' hQP_len htailForall
        have hbnk_eq : (Bool.rec prevTail bnk isNew : List Nat) = if isNew then bnk else prevTail := by
          cases isNew <;> rfl
        have ht_suf' : List.IsSuffix (enc (2 ^ w) P :: t) (Bool.rec prevTail bnk isNew : List Nat) :=
          hbnk_eq.symm ▸ ht_suf
        cases rest with
        | nil =>
          unfold bnbSliceTail at hbnb
          have hle := bnbLeafTail_sound hbnb (enc (2 ^ w) P) t ht_suf'
          rw [hslice_eq] at hle
          exact Nat.le_trans hstep_ip hle
        | cons r0 rs =>
          unfold bnbSliceTail at hbnb
          rcases bnbRecTail_sound hbnb (enc (2 ^ w) P) t ht_suf' with hle | hgo
          · rw [hslice_eq] at hle
            exact Nat.le_trans hstep_ip hle
          · rw [hconv_eq] at hgo
            rw [ip_congr_left (D₂ := convNest (conv Q P :: Ps')) (fun c _ => by
              simp only [convNest]; exact getD_conv_assoc Q P (convNest Ps') c)]
            have hmemTail' : Forall2 (fun s' P' => enc (2 ^ w) P' ∈ bankOf s') tail.tail Ps'.tail := by
              cases hmemTail with
              | nil => cases hrest
              | cons _ hmt => exact hmt
            exact bnbSliceTail_sound_go hw htauPos hrest hQP_len hQPM hlenPs' hmemTail' hsel' hgo

/-- **Top-level soundness of `bnbSliceTail`** on a verified `SliceDAGChain`. -/
theorem bnbSliceTail_sound {w L bound M0 : Nat} {W : List Nat}
    {degOf tauOf_ : Nat → Nat} {bankOf : Nat → List Nat} {sizes : List Nat}
    {slvls : List SliceLvl} (hw : 1 ≤ w) (htauPos : ∀ s, 1 ≤ tauOf_ s)
    (hWlen : W.length = L + 1) (hWlt : ∀ x ∈ W, x < 2 ^ w)
    (hchain : SliceDAGChain w L (RstarOf (2 ^ w) W) degOf tauOf_ bankOf sizes 0 M0 slvls)
    (hM0lt : M0 < 2 ^ w)
    (hbnb : bnbSliceTail (2 ^ w - 1) bound slvls [] 1 = true)
    {Ps : List (List Nat)}
    (hlenPs : Forall2 (fun s P => P.length = degOf s + 1 ∧ P.sum = tauOf_ s) sizes Ps)
    (hmemTail : Forall2 (fun s P => enc (2 ^ w) P ∈ bankOf s) sizes.tail Ps.tail)
    (hsel : SelTail slvls [] (Ps.map (enc (2 ^ w)))) :
    ip (L + 1) (convNest Ps) W ≤ bound := by
  have hQ1 : (1 : Nat) = enc (2 ^ w) [1] := by simp [enc]
  rw [hQ1] at hbnb
  have hip := bnbSliceTail_sound_go hw htauPos hchain (by simp) (by simpa using hM0lt) hlenPs hmemTail hsel hbnb
  have hvecW : vecOfR w (L + 1) (RstarOf (2 ^ w) W) = W := by
    rw [← hWlen]
    exact vecOfR_RstarOf hw W hWlt
  rw [hvecW] at hip
  rw [ip_congr_left (D₂ := convNest ([1] :: Ps)) (fun c _ => by
    simp only [convNest]; exact (getD_conv_one_left (convNest Ps) c).symm)]
  exact hip

/-- **Single 2D window bound via `SliceDAGChain` + `S₃` + `bnbSliceTail`** (drop-in upgrade of
`win2D_bound_of_bnbSliceRaw`, `17.5×` faster in the kernel when paired with named bank constants). -/
theorem win2D_bound_of_bnbSliceTail {k stride w2d r head M0 bound : Nat}
    {bankS3 bank2D : Nat → List Nat} {tailGroups : List (Nat × Nat)}
    {slvls : List SliceLvl}
    (hstr : 3 * k + 1 < stride) (hw : 1 ≤ w2d)
    (hbanks : ∀ s ∈ head :: expandGroups tailGroups, JointBankFactsK stride w2d bankS3 bank2D s)
    (hchain : SliceDAGChain w2d (stride * (3 * k + 1)) (win2DKernel k stride w2d r)
      (fun s => stride * s) tauOf bank2D (head :: expandGroups tailGroups) 0 M0 slvls)
    (hlvls : slvls.map (fun l => (l.1, l.2.2.2.2.1)) =
      (true, bankS3 head) :: (groupNewFlags tailGroups).map (fun p => (p.1, bank2D p.2)))
    (hM0lt : M0 < 2 ^ w2d)
    (hbnb : bnbSliceTail (2 ^ w2d - 1) bound slvls [] 1 = true)
    (bs : List (Fin 9)) (m : Fin 9 → ColorCounts) (e : Word)
    (hbs : bs.length = 3 * k + 1) (he : e.length = 3 * k + 1)
    (hperm : (head :: expandGroups tailGroups).Perm (shapeOf fun b => bs.count b))
    (hm : ∀ b, m b ∈ balancedOf (bs.count b)) :
    count (fun w => inS bs m w && badWord k (r + 4) e w) (words (3 * k + 1)) ≤ bound := by
  have hs1 : 1 ≤ stride := by omega
  let tail := expandGroups tailGroups
  let nz := (List.finRange 9).filter fun b => bs.count b != 0
  have hnz_perm : (head :: tail).Perm (nz.map fun b => bs.count b) :=
    hperm.trans (nonzero_blocks_perm_shapeOf (fun b => bs.count b)).symm
  obtain ⟨bs', hbs'_perm, hbs'_map⟩ := forall2_of_perm_match hnz_perm
  cases bs' with
  | nil => simp at hbs'_map
  | cons b0 btail =>
    simp only [List.map_cons, List.cons.injEq] at hbs'_map
    rcases hbs'_map with ⟨hb0, hbtail⟩
    let cs0 := List.zip bs e
    have hcs0_fst : cs0.map Prod.fst = bs := map_fst_zip_eq (by rw [hbs, he])
    have hwc0 : wordCounts (esub b0 cs0) ∈ simplex head := by
      rcases h : wordCounts (esub b0 cs0) with ⟨x, y, z⟩
      rw [mem_simplex]
      have ht := wordCounts_total (esub b0 cs0)
      rw [h, esub_length_count, hcs0_fst, hb0] at ht
      exact ht
    obtain ⟨sgn, δ, hs3mem⟩ := (hbanks head List.mem_cons_self).s3 (m b0) (hb0 ▸ hm b0) _ hwc0
    let m' : Fin 9 → ColorCounts := fun b => if sgn then negCounts (m b) else m b
    let e' : Word := shiftWord δ (if sgn then negWord e else e)
    have he'_len : e'.length = 3 * k + 1 := by
      simp only [e', shiftWord_length]; cases sgn <;> simp [negWord_length, he]
    have hm' : ∀ b, m' b ∈ balancedOf (bs.count b) := fun b => by
      simp only [m']; cases sgn; exact hm b; exact negCounts_mem_balancedOf (hm b)
    have hcnt_eq : count (fun w => inS bs m w && badWord k (r + 4) e w) (words (3 * k + 1)) =
        count (fun w => inS bs m' w && badWord k (r + 4) e' w) (words (3 * k + 1)) := by
      simp only [m', e']
      cases sgn
      · simp only [Bool.false_eq_true, ite_false]
        apply count_congr_mem; intro w _; rw [badWord_shiftWord]
      · simp only [ite_true]
        rw [count_bad_negWord]
        apply count_congr_mem; intro w _; rw [badWord_shiftWord]
    rw [hcnt_eq]
    let cs := List.zip bs e'
    have hfst : cs.map Prod.fst = bs := map_fst_zip_eq (by rw [hbs, he'_len])
    have hsnd : cs.map Prod.snd = e' := map_snd_zip_eq (by rw [hbs, he'_len])
    have hlen : cs.length = 3 * k + 1 := by rw [List.length_zip, hbs, he'_len, Nat.min_self]
    rw [← hfst, ← hsnd, count_total_bad_colsK k stride r hstr cs m' hlen]
    have hzip_map : ∀ (f : Digit → Digit) (l1 : List (Fin 9)) (l2 : Word),
        List.zip l1 (l2.map f) = (List.zip l1 l2).map (fun q => (q.1, f q.2)) := by
      intro f l1
      induction l1 with
      | nil => intro l2; cases l2 <;> rfl
      | cons x xs ih =>
        intro l2; cases l2 with | nil => rfl | cons y ys =>
          show (x, f y) :: List.zip xs (ys.map f) = (x, f y) :: (List.zip xs ys).map (fun q => (q.1, f q.2))
          rw [ih ys]
    have hesub_map : ∀ (f : Digit → Digit) (b : Fin 9) (l : List (Fin 9 × Digit)),
        esub b (l.map (fun q => (q.1, f q.2))) = (esub b l).map f := by
      intro f b l
      induction l with
      | nil => rfl
      | cons q qs ih =>
        by_cases hq : q.1 = b
        · simp [esub, hq, ih]
        · simp [esub, hq, ih]
    have hrot : ∀ (δ : Digit) (x : ColorCounts), rotC δ x = shiftCounts δ x := by
      intro δ ⟨x1, x2, x3⟩; cases δ <;> rfl
    have hwc0' : wordCounts (esub b0 cs) =
        shiftCounts δ (if sgn then negCounts (wordCounts (esub b0 cs0)) else wordCounts (esub b0 cs0)) := by
      have hesub' : esub b0 cs = shiftWord δ (if sgn then negWord (esub b0 cs0) else esub b0 cs0) := by
        simp only [cs, cs0, e']
        cases sgn
        · simp only [Bool.false_eq_true, ite_false, shiftWord, hzip_map]
          exact hesub_map (fun x => addDigit x δ) b0 (bs.zip e)
        · simp only [ite_true, shiftWord, negWord, hzip_map]
          rw [hesub_map (fun x => addDigit x δ), hesub_map negDigit]
      rw [hesub', wordCounts_shift]
      cases sgn
      · simp only [Bool.false_eq_true, ite_false, hrot]
      · simp only [ite_true, wordCounts_neg, hrot]; rfl
    let mkD : Fin 9 → List Nat := fun b => distJK stride (m' b) (wordCounts (esub b cs))
    have hP0_mem : enc (2 ^ w2d) (mkD b0) ∈ bankS3 head := by
      simp only [mkD, hwc0', m']; exact hs3mem
    have hP0_lt : (mkD b0).length = stride * head + 1 ∧ (mkD b0).sum = tauOf head := by
      have hsub_len : (esub b0 cs).length = head := by rw [esub_length_count, hfst, hb0]
      refine ⟨by simp [mkD, distJK_length, wordCounts_total, hsub_len], ?_⟩
      simp only [mkD, distJK_sum hs1, wordCounts_total, hsub_len]
      exact multinomial_of_mem_balancedOf (hb0 ▸ hm' b0)
    have hblock : ∀ b : Fin 9, bs.count b ∈ head :: tail →
        enc (2 ^ w2d) (mkD b) ∈ bank2D (bs.count b) ∧
        (mkD b).length = stride * bs.count b + 1 ∧ (mkD b).sum = tauOf (bs.count b) := by
      intro b hmem
      have hsub_len : (esub b cs).length = bs.count b := by rw [esub_length_count, hfst]
      have hwc : wordCounts (esub b cs) ∈ simplex (bs.count b) := by
        rcases h : wordCounts (esub b cs) with ⟨x, y, z⟩
        rw [mem_simplex]; have ht := wordCounts_total (esub b cs); rw [h, hsub_len] at ht; exact ht
      refine ⟨(hbanks _ hmem).mem (m' b) (hm' b) _ hwc, ?_, ?_⟩
      · simp [mkD, distJK_length, wordCounts_total, hsub_len]
      · simp only [mkD, distJK_sum hs1, wordCounts_total, hsub_len]
        exact multinomial_of_mem_balancedOf (hm' b)
    have htail_all : Forall2
        (fun s P => enc (2 ^ w2d) P ∈ bank2D s ∧ P.length = stride * s + 1 ∧ P.sum = tauOf s)
        tail (btail.map mkD) := by
      have hgen : ∀ (bs_l : List (Fin 9)) (sz_l : List Nat),
          bs_l.map (fun b => bs.count b) = sz_l →
          (∀ s ∈ sz_l, s ∈ head :: tail) →
          Forall2 (fun s P => enc (2 ^ w2d) P ∈ bank2D s ∧ P.length = stride * s + 1 ∧ P.sum = tauOf s)
            sz_l (bs_l.map mkD) := by
        intro bs_l
        induction bs_l with
        | nil => intro sz_l h _; cases h; exact Forall2.nil
        | cons x xs ih =>
          intro sz_l h hall
          cases sz_l with
          | nil => simp at h
          | cons s ss =>
            simp only [List.map_cons, List.cons.injEq] at h
            rcases h with ⟨hxs, hss⟩
            rw [List.map_cons]
            refine Forall2.cons ?_ (ih ss hss fun t ht => hall t (List.mem_cons_of_mem _ ht))
            have hb := hblock x (hxs ▸ hall s List.mem_cons_self)
            rwa [hxs] at hb
      exact hgen btail tail hbtail (fun s hs => List.mem_cons_of_mem _ hs)
    cases hslv : slvls with
    | nil => rw [hslv] at hlvls; simp at hlvls
    | cons l0 lrest =>
      rw [hslv] at hlvls
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hlvls
      rcases l0 with ⟨isNew0, psh0, dsh0, sm0, bnk0, Rn0⟩
      rcases hlvls with ⟨⟨rfl, rfl⟩, hlrest⟩
      have htail_mem : Forall2 (fun s P => enc (2 ^ w2d) P ∈ bank2D s) tail (btail.map mkD) :=
        forall2_imp (fun _ _ h => h.1) htail_all
      have htail_len : Forall2 (fun s P => P.length = stride * s + 1 ∧ P.sum = tauOf s)
          tail (btail.map mkD) := forall2_imp (fun _ _ h => h.2) htail_all
      obtain ⟨Ps', hPs'_perm, hPs'_R, hPs'_sel⟩ :=
        exists_perm_selTail_groups (enc (2 ^ w2d)) tailGroups lrest (btail.map mkD) hlrest htail_mem
      have hcs_eq : ∀ c, (jointColsK stride m' cs).getD c 0 = (convNest (mkD b0 :: Ps')).getD c 0 := by
        intro c
        rw [convNest_filter_nonzero cs m' (by simpa [hfst] using hm') c]
        simp only [hfst]
        exact (convNest_perm (hbs'_perm.map mkD) c).trans
          (convNest_perm (List.Perm.cons (mkD b0) hPs'_perm) c)
      rw [ip_congr_left (fun c _ => hcs_eq c)]
      have hmem_suf : ∃ t0, List.IsSuffix (enc (2 ^ w2d) (mkD b0) :: t0) (bankS3 head) := by
        rcases List.append_of_mem hP0_mem with ⟨p1, p2, hp⟩
        exact ⟨p2, ⟨p1, by simpa using hp.symm⟩⟩
      rcases hmem_suf with ⟨t0, ht0⟩
      have hsel_all : SelTail slvls [] ((mkD b0 :: Ps').map (enc (2 ^ w2d))) := by
        rw [hslv]
        simp only [List.map_cons, SelTail, ite_true]
        exact ⟨t0, ht0, hPs'_sel (enc (2 ^ w2d) (mkD b0) :: t0)⟩
      exact bnbSliceTail_sound hw one_le_tauOf (winWK_length k stride r) (winWK_lt k stride r w2d hw)
        hchain hM0lt hbnb (Forall2.cons hP0_lt (hPs'_R _ htail_len))
        (by simpa using hPs'_R _ htail_mem) hsel_all

/-- Symbolic-bank wrapper for `win2D_bound_of_bnbSliceTail`: allows `slvls` to store named-constant
banks (`bankS3Sym`, `bank2DSym`) so `hlvls` closes by `rfl` with zero `simp` overhead. -/
theorem win2D_bound_of_bnbSliceTail_sym {k stride w2d r head M0 bound : Nat}
    {bankS3Sym bank2DSym bankS3 bank2D : Nat → List Nat} {tailGroups : List (Nat × Nat)}
    {slvls : List SliceLvl}
    (hstr : 3 * k + 1 < stride) (hw : 1 ≤ w2d)
    (hs3eq : ∀ s, bankS3Sym s = bankS3 s)
    (h2deq : ∀ s, bank2DSym s = bank2D s)
    (hbanks : ∀ s ∈ head :: expandGroups tailGroups, JointBankFactsK stride w2d bankS3 bank2D s)
    (hchain : SliceDAGChain w2d (stride * (3 * k + 1)) (win2DKernel k stride w2d r)
      (fun s => stride * s) tauOf bank2D (head :: expandGroups tailGroups) 0 M0 slvls)
    (hlvls : slvls.map (fun l => (l.1, l.2.2.2.2.1)) =
      (true, bankS3Sym head) :: (groupNewFlags tailGroups).map (fun p => (p.1, bank2DSym p.2)))
    (hM0lt : M0 < 2 ^ w2d)
    (hbnb : bnbSliceTail (2 ^ w2d - 1) bound slvls [] 1 = true)
    (bs : List (Fin 9)) (m : Fin 9 → ColorCounts) (e : Word)
    (hbs : bs.length = 3 * k + 1) (he : e.length = 3 * k + 1)
    (hperm : (head :: expandGroups tailGroups).Perm (shapeOf fun b => bs.count b))
    (hm : ∀ b, m b ∈ balancedOf (bs.count b)) :
    count (fun w => inS bs m w && badWord k (r + 4) e w) (words (3 * k + 1)) ≤ bound := by
  have hlvls' : slvls.map (fun l => (l.1, l.2.2.2.2.1)) =
      (true, bankS3 head) :: (groupNewFlags tailGroups).map (fun p => (p.1, bank2D p.2)) := by
    rw [hlvls, hs3eq]
    congr 1
    exact List.map_congr_left fun p _ => congrArg (Prod.mk p.1) (h2deq p.2)
  exact win2D_bound_of_bnbSliceTail hstr hw hbanks hchain hlvls' hM0lt hbnb bs m e hbs he hperm hm

end TokushigeSliceBnB
