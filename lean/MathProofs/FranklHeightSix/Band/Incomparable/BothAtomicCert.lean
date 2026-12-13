import MathProofs.FranklHeightSix.Band.Incomparable.BothAtomicLargeBScalar
import MathProofs.FranklHeightSix.Band.TwoZero.Symmetry

/-!
# Kernel-checked `rfl` certificate for bounded incomparable both-atomic pairs

Discharges all remaining bounded incomparable both-atomic `TwoZero` pairs in bands `k = 3, 4`
(WLOG `b ≤ c`, `h ≤ 1`, and X-sides disjoint `u_B + u_C ≤ R`):

* `b = 4, h = 0, c ≥ 5` for `13 ≤ n ≤ 17`,
* `b ≥ 5, c ≥ 5, b - h ≥ 4` for `13 ≤ n ≤ 65` (with `b - h = 4, n ≥ 18` handled analytically
  by `both_atomic_b4_c5_arith`).

All finite checks reduce purely in the Lean kernel by `rfl` under default heartbeats.
-/

namespace FranklHeightSix

namespace BothAtomicCert

/-- Pure `Bool` universal quantifier over `[lo, lo + len)`. -/
def allRange (lo : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | len + 1, p => p lo && allRange (lo + 1) len p

theorem allRange_spec {lo len : ℕ} {p : ℕ → Bool} (h : allRange lo len p = true)
    {x : ℕ} (hlo : lo ≤ x) (hhi : x < lo + len) : p x = true := by
  induction len generalizing lo with
  | zero => omega
  | succ len ih =>
    unfold allRange at h
    rw [Bool.and_eq_true] at h
    rcases (show x = lo ∨ lo + 1 ≤ x by omega) with rfl | hgt
    · exact h.1
    · exact ih h.2 hgt (by omega)

/-- Binary-search integer square-root upper bound (returns `hi` when fuel runs out so
`a * a ≤ z → a ≤ hi` is preserved inductively). -/
def isqrtStep (z lo hi : ℕ) : ℕ → ℕ
  | 0 => hi
  | fuel + 1 =>
    let mid := (lo + hi + 1) / 2
    if mid * mid ≤ z then isqrtStep z mid hi fuel
    else isqrtStep z lo (mid - 1) fuel

def isqrt7 (z : ℕ) : ℕ := isqrtStep z 0 127 7

theorem isqrtStep_ge {z lo hi fuel : ℕ} (hhi : ∀ a, a * a ≤ z → a ≤ hi) :
    ∀ a, a * a ≤ z → a ≤ isqrtStep z lo hi fuel := by
  induction fuel generalizing lo hi with
  | zero => exact hhi
  | succ fuel ih =>
    intro a ha
    unfold isqrtStep
    dsimp only
    split_ifs with hmid
    · exact ih hhi a ha
    · refine ih (fun b hb => ?_) a ha
      by_contra hgt
      have hge : (lo + hi + 1) / 2 ≤ b := by omega
      exact hmid ((Nat.mul_le_mul hge hge).trans hb)

theorem isqrt7_ge {z a : ℕ} (ha127 : a ≤ 127) (ha : a * a ≤ z) : a ≤ isqrt7 z := by
  unfold isqrt7
  have h1 : ∀ b, b * b ≤ z → b ≤ max 127 z := fun b hb => by
    by_cases h0 : b = 0
    · omega
    · have : b ≤ b * b := Nat.le_mul_self b; omega
  -- Apply `isqrtStep_ge` to `min a 127`? Simpler: prove directly by induction with `a ≤ hi`.
  clear h1
  suffices ∀ fuel lo hi, a ≤ hi → a * a ≤ z → a ≤ isqrtStep z lo hi fuel from
    this 7 0 127 ha127 ha
  intro fuel
  induction fuel with
  | zero => intro _ _ h _; exact h
  | succ fuel ih =>
    intro lo hi hle hsq
    unfold isqrtStep; dsimp only
    split_ifs with hmid
    · exact ih _ hi hle hsq
    · refine ih lo _ ?_ hsq
      by_contra hgt
      have hge : (lo + hi + 1) / 2 ≤ a := by omega
      exact hmid ((Nat.mul_le_mul hge hge).trans hsq)

/-- Monotone suffix pruner: certifies that no incomparable both-atomic pair with `b ≥ b0` and
`c ≥ c0` can exist at parameters `(D, R, r, n)`. -/
def suffixDead (D R r n b0 c0 : ℕ) : Bool :=
  let dsum := 2 * D - R - r / (b0 - 1) - r / (c0 - 1)
  let s2R := isqrt7 (2 * R)
  if dsum ≤ 2 * (1 + s2R) || dsum ≤ 3 then false
  else
    let Imax := (2 * R) / (dsum - 3)
    let bigF := (dsum + 1) / 2
    if bigF ≤ Imax then false
    else
      let minCap1 := Imax + D / (bigF - Imax)
      let dbm1 := dsum - minCap1
      let minCap :=
        if dbm1 > Imax then min minCap1 (Imax + D / (dbm1 - Imax))
        else minCap1
      let dbm := dsum - minCap
      if dbm ≤ 1 then false
      else
        let cLb := max c0 (((dbm - 1) * (dbm - 1) + R) / (R + 1))
        let dsum1 := 2 * D - R - r / (b0 - 1) - r / (cLb - 1)
        let dbm1' := max dbm (dsum1 - minCap)
        let O1 := (2 * R) / (dbm1' - 1)
        let ru1 := r - D + minCap + r / (cLb - 1)
        let ok1 := (dbm1' ≤ ru1 + 2 + O1) && (dbm1' ≤ n - b0 - 1)
        if ok1 then false
        else
          let bLb := max b0 (((dbm - 1) * (dbm - 1) + R) / (R + 1))
          let dsum2 := 2 * D - R - r / (bLb - 1) - r / (c0 - 1)
          let dbm2' := max dbm (dsum2 - minCap)
          let O2 := (2 * R) / (dbm2' - 1)
          let ru2 := r - D + minCap + r / (bLb - 1)
          let ok2 := (dbm2' ≤ ru2 + 2 + O2) && (dbm2' ≤ n - c0 - 1)
          !ok2

/-- Case-disjunction refutation at a single `(dB, dC)` pair. -/
def checkPairCases (D R r rB rC sRem dB dC mB ob qB qC : ℕ) : Bool :=
  let twoR := 2 * R
  let oc := if dC > 1 then min sRem (twoR / (dC - 1)) else sRem
  let ok00 := dB == dC && (dB == 0 || mB ≤ twoR)
  let ok01 := dC > 0 && dB ≤ 1 && dC ≤ r - D + dB + rB + 2 + oc && (dC - 1) * qB ≤ twoR
  let ok10 := dB > 0 && dC ≤ 1 && dB ≤ r - D + dC + rC + 2 + ob && (dB - 1) * qC ≤ twoR
  let I :=
    let I0 := min ob oc
    if dB + dC > 3 then min I0 (twoR / (dB + dC - 3)) else I0
  let ok11 := dB > 0 && dC > 0 && (dB - I) * (dC - I) ≤ D &&
    dB ≤ r - D + dC + rC + 2 + ob && dC ≤ r - D + dB + rB + 2 + oc &&
    (dB - 1) * qC ≤ twoR && (dC - 1) * qB ≤ twoR
  !(ok00 || ok01 || ok10 || ok11)

/-- Single `(dB, dC)` pair verifier inside `checkCell`. -/
def checkPair (D R r bp cp rB rC SC0 rhs0 rhsComb rhsWBBase rhsWCBase
    sRem powRem dB mB sB lB ob dC : ℕ) : Bool :=
  let R2 := R * R
  let sC := max 2 (SC0 - dC)
  let lC := max 1 (max (D - dC - rC) (sC - R))
  if lB + lC > R || sB + sC > 3 * R then true
  else
    let vBmin := max lB (sB + lC - R)
    let vCmin := max lC (sC + lB - R)
    if vBmin > R || vCmin > R then true
    else
      let mC := max ((dC - 1) * (dC - 1)) (3 * dC)
      let both := D - dB - dC
      if bp * (mB + both * (cp + 1)) + cp * (mC + both * (bp + 1)) > rhs0 then true
      else
        let vsumMin := max (vBmin + vCmin) (sB + sC - R)
        if vsumMin > R && powRem > 0 && max lB lC * (vsumMin - R) > powRem then true
        else
          let qB := projQ r lB + projQ r (max vBmin ((sB + 1) / 2))
          let qC := projQ r lC + projQ r (max vCmin ((sC + 1) / 2))
          let PBlo := max (lB * vBmin) (if sB ≥ 2 * lB then lB * (sB - lB) else lB * lB)
          let PClo := max (lC * vCmin) (if sC ≥ 2 * lC then lC * (sC - lC) else lC * lC)
          if PBlo + PClo > R2 then true
          else
            let WB := mB + (D - dB - both) * qB + both * max qB (cp + 1)
            let WC := mC + (D - dC - both) * qC + both * max qC (bp + 1)
            if R * (bp * WB + cp * WC) + 2 * (cp - bp) * PClo > rhsComb then true
            else
              let PBhi := min (R2 - PClo) (R * (R - lC))
              let PChi := min (R2 - PBlo) (R * (R - lB))
              if R * WB + 2 * PBlo > cp * PChi + rhsWBBase then true
              else if R * WC + 2 * PClo > bp * PBhi + rhsWCBase then true
              else checkPairCases D R r rB rC sRem dB dC mB ob qB qC

/-- Single-cell verifier for fixed `(D, R, r, n, b, c, h)` iterating only over `(dB, dC)`. -/
def checkCell (D R r n b c h : ℕ) : Bool :=
  if b + c > n - 2 + h then true
  else if b - h - 2 < 3 && n ≥ 18 then true
  else
    let bp := b - h - 2
    let cp := c - h - 2
    let rB := r / (b - 1)
    let rC := r / (c - 1)
    let SB0 := 2 * r + D - (b * (r + 2) + 1) / (b - 1)
    let SC0 := 2 * r + D - (c * (r + 2) + 1) / (c - 1)
    let dsum := max (SB0 + SC0 - 3 * R) (2 * D - R - rB - rC)
    let ubB := min (n - b - 1) (1 + isqrt7 ((c - h) * (R + 1)))
    let ubC := min (n - c - 1) (1 + isqrt7 ((b - h) * (R + 1)))
    if ubB + ubC < dsum then true
    else
      let minCap :=
        let s2R := isqrt7 (2 * R)
        if dsum > 2 * (1 + s2R) && dsum > 3 then
          let Imax := (2 * R) / (dsum - 3)
          let bigF := (dsum + 1) / 2
          if bigF > Imax then Imax + D / (bigF - Imax) else D
        else D
      let R2 := R * R
      let twoR := 2 * R
      let rhs0 := (bp * cp + 2 * cp) * R + 2 * bp * cp + 2 * bp + 2 * cp
      let rhsComb := R * rhs0
      let rhsWBBase := 2 * R2 + (cp + 2) * R
      let rhsWCBase := 2 * R2 + (bp + 2) * R
      let sRem := n + h - b - c - 2
      let powRem := if sRem < 20 then 2 ^ sRem else 0
      let dBlo := dsum - ubC
      allRange dBlo (ubB + 1 - dBlo) fun dB =>
        let mB := max ((dB - 1) * (dB - 1)) (3 * dB)
        if bp * mB > rhs0 then true
        else
          let sB := max 2 (SB0 - dB)
          let lB := max 1 (max (D - dB - rB) (sB - R))
          let ob := if dB > 1 then min sRem (twoR / (dB - 1)) else sRem
          let dChi := if dB ≤ minCap then ubC else min ubC minCap
          let dClo := dsum - dB
          allRange dClo (dChi + 1 - dClo) fun dC =>
            checkPair D R r bp cp rB rC SC0 rhs0 rhsComb rhsWBBase rhsWCBase
              sRem powRem dB mB sB lB ob dC

def checkC (D R r n b c : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if suffixDead D R r n b c then true
    else checkCell D R r n b c 0 && checkCell D R r n b c 1 && checkC D R r n b (c + 1) fuel

def checkB (D R r n b : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if suffixDead D R r n b b then true
    else checkC D R r n b b (n - b - b) && checkB D R r n (b + 1) fuel

def checkN (k n : ℕ) : Bool :=
  checkB (n + 1) (n + k - 2) (n + k - 1) n 5 (n / 2 + 1 - 5)

def checkB4 (k n : ℕ) : Bool :=
  allRange 5 (n - 10) fun c => checkCell (n + 1) (n + k - 2) (n + k - 1) n 4 c 0

/-! ### Pure kernel `rfl` certificates -/

theorem cert_b4_13_17 : allRange 13 5 (fun n => checkB4 3 n && checkB4 4 n) = true := rfl
theorem cert_ge5_13_16 : allRange 13 4 (fun n => checkN 3 n && checkN 4 n) = true := rfl
theorem cert_ge5_17_20 : allRange 17 4 (fun n => checkN 3 n && checkN 4 n) = true := rfl
theorem cert_ge5_21_24 : allRange 21 4 (fun n => checkN 3 n && checkN 4 n) = true := rfl
theorem cert_ge5_25_28 : allRange 25 4 (fun n => checkN 3 n && checkN 4 n) = true := rfl
theorem cert_ge5_29_32 : allRange 29 4 (fun n => checkN 3 n && checkN 4 n) = true := rfl
theorem cert_ge5_33_36 : allRange 33 4 (fun n => checkN 3 n && checkN 4 n) = true := rfl
theorem cert_ge5_37_40 : allRange 37 4 (fun n => checkN 3 n && checkN 4 n) = true := rfl
theorem cert_ge5_41_44 : allRange 41 4 (fun n => checkN 3 n && checkN 4 n) = true := rfl
theorem cert_ge5_45_50 : allRange 45 6 (fun n => checkN 3 n && checkN 4 n) = true := rfl
theorem cert_ge5_51_57 : allRange 51 7 (fun n => checkN 3 n && checkN 4 n) = true := rfl
theorem cert_ge5_58_65 : allRange 58 8 (fun n => checkN 3 n && checkN 4 n) = true := rfl

/-! ### Witness bundle and soundness proofs -/

/-- Pure natural-number witness bundling all inequalities satisfied by an incomparable
both-atomic `TwoZero` pair (WLOG `b ≤ c`, `h ≤ 1`, X-sides disjoint `uB + uC ≤ R`). -/
structure Witness where
  n : ℕ
  k : ℕ
  R : ℕ
  r : ℕ
  b : ℕ
  c : ℕ
  h : ℕ
  uB : ℕ
  vB : ℕ
  uC : ℕ
  vC : ℕ
  dB : ℕ
  dC : ℕ
  WB : ℕ
  WC : ℕ
  h13 : 13 ≤ n
  hn65 : n ≤ 65
  hk3 : 3 ≤ k
  hk4 : k ≤ 4
  hR : R + 2 = n + k
  hr : r + 1 = n + k
  hb4 : 4 ≤ b
  hc5 : 5 ≤ c
  hbc : b ≤ c
  hh1 : h ≤ 1
  hbh : 4 ≤ b - h
  hsum_bc : b + c ≤ n - 2 + h
  huB : 1 ≤ uB
  hvB : 1 ≤ vB
  huC : 1 ≤ uC
  hvC : 1 ≤ vC
  huBR : uB ≤ R
  hvBR : vB ≤ R
  huCR : uC ≤ R
  hvCR : vC ≤ R
  hX : uB + uC ≤ R
  hSsum : uB + vB + uC + vC ≤ 3 * R
  hPK : uB * vB + uC * vC ≤ R * R
  hdB_D : dB ≤ n + 1
  hdC_D : dC ≤ n + 1
  hdB_ub : dB ≤ n - b - 1
  hdC_ub : dC ≤ n - c - 1
  hWB : R * WB + 2 * (uB * vB + uC * vC) ≤ (c - h) * (uC * vC) + 2 * (R * R) + (c - h) * R
  hWC : R * WC + 2 * (uB * vB + uC * vC) ≤ (b - h) * (uB * vB) + 2 * (R * R) + (b - h) * R
  h3B : (b - 1) * (r - uB + (r - vB) + (n + 1 - dB)) ≤ b * (n + 1 + k) + 1
  h3C : (c - 1) * (r - uC + (r - vC) + (n + 1 - dC)) ≤ c * (n + 1 + k) + 1
  h2Bu : (b - 1) * (r - uB + (n + 1 - dB)) ≤ b * r
  h2Bv : (b - 1) * (r - vB + (n + 1 - dB)) ≤ b * r
  h2Cu : (c - 1) * (r - uC + (n + 1 - dC)) ≤ c * r
  h2Cv : (c - 1) * (r - vC + (n + 1 - dC)) ≤ c * r
  hlowB : let both := n + 1 - dB - dC
    let qB := projQ r uB + projQ r vB
    max ((dB - 1) ^ 2) (3 * dB) + (n + 1 - dB - both) * qB + both * max qB (c - 1 - h) ≤ WB
  hlowC : let both := n + 1 - dB - dC
    let qC := projQ r uC + projQ r vC
    max ((dC - 1) ^ 2) (3 * dC) + (n + 1 - dC - both) * qC + both * max qC (b - 1 - h) ≤ WC
  hshB : uB * (vB + vC - R) ≤ 2 ^ (n + h - b - c - 2)
  hshC : uC * (vC + vB - R) ≤ 2 ^ (n + h - b - c - 2)
  hcase :
    (dB = dC ∧ (dB = 0 ∨ max ((dB - 1) ^ 2) (3 * dB) ≤ 2 * R)) ∨
    (0 < dC ∧ dB ≤ 1 ∧ ∃ oc, oc ≤ n + h - b - c - 2 ∧ (dC - 1) * oc ≤ 2 * R ∧
      dC ≤ r - uB + 2 + oc ∧ (dC - 1) * (projQ r uB + projQ r vB) ≤ 2 * R) ∨
    (0 < dB ∧ dC ≤ 1 ∧ ∃ ob, ob ≤ n + h - b - c - 2 ∧ (dB - 1) * ob ≤ 2 * R ∧
      dB ≤ r - uC + 2 + ob ∧ (dB - 1) * (projQ r uC + projQ r vC) ≤ 2 * R) ∨
    (0 < dB ∧ 0 < dC ∧ ∃ ob oc I,
      ob ≤ n + h - b - c - 2 ∧ oc ≤ n + h - b - c - 2 ∧
      (dB - 1) * ob ≤ 2 * R ∧ (dC - 1) * oc ≤ 2 * R ∧
      I ≤ ob ∧ I ≤ oc ∧ I * (dB + dC - 3) ≤ 2 * R ∧ (dB - I) * (dC - I) ≤ n + 1 ∧
      dB ≤ r - uC + 2 + ob ∧ dC ≤ r - uB + 2 + oc ∧
      (dB - 1) * (projQ r uC + projQ r vC) ≤ 2 * R ∧
      (dC - 1) * (projQ r uB + projQ r vB) ≤ 2 * R)

namespace Witness

private theorem div_mono_denom {a b₁ b₂ : ℕ} (h1 : 0 < b₁) (hle : b₁ ≤ b₂) :
    a / b₂ ≤ a / b₁ :=
  Nat.div_le_div_left hle h1

private theorem mul_le_div_iff {a b c : ℕ} (hb : 0 < b) (h : b * a ≤ c) : a ≤ c / b :=
  (Nat.le_div_iff_mul_le hb).2 (by simpa [mul_comm] using h)

theorem two_cell_le {m r u D d : ℕ} (h2 : (m - 1) * (r - u + (D - d)) ≤ m * r) (hm : 2 ≤ m)
    (hu : u ≤ r) (hd : d ≤ D) : D - d - r / (m - 1) ≤ u := by
  have h1 : (m - 1) * (r - u + (D - d)) ≤ (m - 1) * r + r := by
    have : m * r = (m - 1) * r + r := by
      have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel (by omega)
      calc m * r = ((m - 1) + 1) * r := by rw [hm1]
        _ = (m - 1) * r + r := by rw [Nat.add_mul, one_mul]
    omega
  have h2' : (m - 1) * (D - d - u) ≤ r := by
    by_cases hdu : u ≤ D - d
    · have : r - u + (D - d) = r + (D - d - u) := by omega
      rw [this, mul_add] at h1; omega
    · have : D - d - u = 0 := by omega
      rw [this, mul_zero]; exact Nat.zero_le _
  have hdiv : D - d - u ≤ r / (m - 1) := mul_le_div_iff (by omega) h2'
  omega

theorem two_cell_ru_le {m r u D d : ℕ} (h2 : (m - 1) * (r - u + (D - d)) ≤ m * r) (hm : 2 ≤ m)
    (hu : u ≤ r) (hd : d ≤ D) : r - u ≤ r - D + d + r / (m - 1) := by
  have := two_cell_le h2 hm hu hd; omega

theorem three_cell_le {m r u v D d : ℕ}
    (h3 : (m - 1) * (r - u + (r - v) + (D - d)) ≤ m * (r + 2) + 1)
    (hm : 2 ≤ m) (hu : u ≤ r) (hv : v ≤ r) (hd : d ≤ D) :
    2 * r + D - (m * (r + 2) + 1) / (m - 1) - d ≤ u + v := by
  have hdiv : r - u + (r - v) + (D - d) ≤ (m * (r + 2) + 1) / (m - 1) :=
    mul_le_div_iff (by omega) h3
  omega

theorem dsum_ge_two_cell (w : Witness) {b0 c0 : ℕ} (hb0 : 2 ≤ b0) (hc0 : 2 ≤ c0)
    (hb : b0 ≤ w.b) (hc : c0 ≤ w.c) :
    2 * (w.n + 1) - w.R - w.r / (b0 - 1) - w.r / (c0 - 1) ≤ w.dB + w.dC := by
  have huB : w.uB ≤ w.r := by have := w.huBR; have := w.hR; have := w.hr; omega
  have huC : w.uC ≤ w.r := by have := w.huCR; have := w.hR; have := w.hr; omega
  have h1 := two_cell_le w.h2Bu (by omega) huB w.hdB_D
  have h2 := two_cell_le w.h2Cu (by omega) huC w.hdC_D
  have hmB : w.r / (w.b - 1) ≤ w.r / (b0 - 1) := div_mono_denom (by omega) (by omega)
  have hmC : w.r / (w.c - 1) ≤ w.r / (c0 - 1) := div_mono_denom (by omega) (by omega)
  have hX := w.hX
  omega

theorem sq_le_wout_ub (w : Witness) :
    (w.dB - 1) * (w.dB - 1) ≤ (w.c - w.h) * (w.R + 1) ∧
    (w.dC - 1) * (w.dC - 1) ≤ (w.b - w.h) * (w.R + 1) := by
  have hWB_le : w.WB ≤ (w.c - w.h) * (w.R + 1) := by
    have h1 : w.R * w.WB ≤ w.R * ((w.c - w.h) * (w.R + 1)) := by
      have hpc : w.uC * w.vC ≤ w.R * w.R := Nat.mul_le_mul w.huCR w.hvCR
      have hch : 2 ≤ w.c - w.h := by have := w.hc5; have := w.hh1; omega
      have hsub : (w.c - w.h) * (w.uC * w.vC) =
          (w.c - w.h - 2) * (w.uC * w.vC) + 2 * (w.uC * w.vC) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hch]
      have hmul := Nat.mul_le_mul_left (w.c - w.h - 2) hpc
      have hsubR : (w.c - w.h - 2) * (w.R * w.R) + 2 * (w.R * w.R) =
          (w.c - w.h) * (w.R * w.R) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hch]
      nlinarith only [w.hWB, hsub, hmul, hsubR]
    exact Nat.le_of_mul_le_mul_left h1 (by have := w.h13; have := w.hk3; have := w.hR; omega)
  have hWC_le : w.WC ≤ (w.b - w.h) * (w.R + 1) := by
    have h1 : w.R * w.WC ≤ w.R * ((w.b - w.h) * (w.R + 1)) := by
      have hpb : w.uB * w.vB ≤ w.R * w.R := Nat.mul_le_mul w.huBR w.hvBR
      have hbh : 2 ≤ w.b - w.h := by have := w.hbh; omega
      have hsub : (w.b - w.h) * (w.uB * w.vB) =
          (w.b - w.h - 2) * (w.uB * w.vB) + 2 * (w.uB * w.vB) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hbh]
      have hmul := Nat.mul_le_mul_left (w.b - w.h - 2) hpb
      have hsubR : (w.b - w.h - 2) * (w.R * w.R) + 2 * (w.R * w.R) =
          (w.b - w.h) * (w.R * w.R) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hbh]
      nlinarith only [w.hWC, hsub, hmul, hsubR]
    exact Nat.le_of_mul_le_mul_left h1 (by have := w.h13; have := w.hk3; have := w.hR; omega)
  have hsqB : (w.dB - 1) * (w.dB - 1) ≤ w.WB := by
    have hlowB := w.hlowB; dsimp only at hlowB
    have h1 : (w.dB - 1) ^ 2 ≤ w.WB :=
      (le_max_left _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hlowB))
    simpa [sq] using h1
  have hsqC : (w.dC - 1) * (w.dC - 1) ≤ w.WC := by
    have hlowC := w.hlowC; dsimp only at hlowC
    have h1 : (w.dC - 1) ^ 2 ≤ w.WC :=
      (le_max_left _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hlowC))
    simpa [sq] using h1
  exact ⟨hsqB.trans hWB_le, hsqC.trans hWC_le⟩

/-- Core `minCap` bound shared by `suffixDead` and `checkCell`: if `dB + dC ≥ dsum`,
`dsum > 2*(1 + isqrt7 (2*R))`, `dsum > 3`, and `bigF := (dsum + 1) / 2 > Imax := (2*R)/(dsum-3)`,
then `min dB dC ≤ Imax + (n + 1) / (M - Imax)` for any `Imax < M ≤ max dB dC`. -/
theorem min_d_le_of_max_ge (w : Witness) {dsum M : ℕ}
    (hdsum : dsum ≤ w.dB + w.dC)
    (hbig2R : 2 * (1 + isqrt7 (2 * w.R)) < dsum)
    (hdsum3 : 3 < dsum)
    (hM_gt : (2 * w.R) / (dsum - 3) < M)
    (hM_le : M ≤ max w.dB w.dC) :
    min w.dB w.dC ≤ (2 * w.R) / (dsum - 3) + (w.n + 1) / (M - (2 * w.R) / (dsum - 3)) := by
  set Imax := (2 * w.R) / (dsum - 3)
  have hM_le_D : M ≤ w.n + 1 := by
    have h1 : max w.dB w.dC ≤ w.n + 1 := max_le w.hdB_D w.hdC_D
    exact hM_le.trans h1
  have hD_ge : M - Imax ≤ w.n + 1 := (Nat.sub_le M Imax).trans hM_le_D
  have h1_le : 1 ≤ Imax + (w.n + 1) / (M - Imax) := by
    have hpos : 0 < M - Imax := Nat.sub_pos_of_lt hM_gt
    have hq : 1 ≤ (w.n + 1) / (M - Imax) :=
      (Nat.le_div_iff_mul_le hpos).2 (by rw [one_mul]; exact hD_ge)
    exact hq.trans (Nat.le_add_left _ _)
  rcases w.hcase with ⟨heq, h0 | h2R⟩ | ⟨_, hdB1, _⟩ | ⟨_, hdC1, _⟩ |
      ⟨_, _, _, _, I, _, _, _, _, _, _, hI, hprod, _, _, _, _⟩
  · omega
  · have hsq : (w.dB - 1) * (w.dB - 1) ≤ 2 * w.R := by
      have : (w.dB - 1) ^ 2 ≤ 2 * w.R := (le_max_left _ _).trans h2R
      simpa [sq] using this
    have hle := isqrt7_ge (by have := w.hdB_D; have := w.hn65; omega) hsq
    omega
  · omega
  · omega
  · have hI_le : I ≤ Imax := by
      have : (dsum - 3) * I ≤ 2 * w.R := by
        have := Nat.mul_le_mul_left I (show dsum - 3 ≤ w.dB + w.dC - 3 by omega)
        nlinarith only [this, hI]
      exact mul_le_div_iff (by omega) this
    have hprod' : (M - Imax) * (min w.dB w.dC - Imax) ≤ w.n + 1 := by
      rcases le_total w.dB w.dC with hle | hle
      · have hm1 : min w.dB w.dC = w.dB := min_eq_left hle
        have hm2 : max w.dB w.dC = w.dC := max_eq_right hle
        rw [hm1]; rw [hm2] at hM_le
        have := Nat.mul_le_mul (show w.dB - Imax ≤ w.dB - I by omega)
          (show M - Imax ≤ w.dC - I by omega)
        nlinarith only [this, hprod]
      · have hm1 : min w.dB w.dC = w.dC := min_eq_right hle
        have hm2 : max w.dB w.dC = w.dB := max_eq_left hle
        rw [hm1]; rw [hm2] at hM_le
        have := Nat.mul_le_mul (show M - Imax ≤ w.dB - I by omega)
          (show w.dC - Imax ≤ w.dC - I by omega)
        nlinarith only [this, hprod]
    have hdiv : min w.dB w.dC - Imax ≤ (w.n + 1) / (M - Imax) :=
      mul_le_div_iff (by omega) hprod'
    omega

/-- Soundness of `suffixDead`: if `suffixDead (n+1) R r n b0 c0 = true`, then no `Witness`
with `b0 ≤ w.b` and `c0 ≤ w.c` exists. -/
theorem suffixDead_sound (w : Witness) {b0 c0 : ℕ} (hb0 : 2 ≤ b0) (hc0 : 2 ≤ c0)
    (hb : b0 ≤ w.b) (hc : c0 ≤ w.c)
    (hdead : suffixDead (w.n + 1) w.R w.r w.n b0 c0 = true) : False := by
  unfold suffixDead at hdead
  set D := w.n + 1
  set dsum := 2 * D - w.R - w.r / (b0 - 1) - w.r / (c0 - 1)
  set s2R := isqrt7 (2 * w.R)
  have hdsum : dsum ≤ w.dB + w.dC := w.dsum_ge_two_cell hb0 hc0 hb hc
  have h1 : ¬ ((decide (dsum ≤ 2 * (1 + s2R)) || decide (dsum ≤ 3)) = true) := by
    intro h
    rw [ite_eq_left h] at hdead
    exact Bool.false_ne_true hdead
  rw [ite_eq_right h1] at hdead
  have hbig2R : 2 * (1 + s2R) < dsum := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at h1; exact h1.1
  have hdsum3 : 3 < dsum := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at h1; exact h1.2
  set Imax := (2 * w.R) / (dsum - 3)
  set bigF := (dsum + 1) / 2
  have h2 : ¬ (bigF ≤ Imax) := by
    intro h
    rw [ite_eq_left h] at hdead
    exact Bool.false_ne_true hdead
  rw [ite_eq_right h2] at hdead
  have hbigF_gt : Imax < bigF := by omega
  have hmax_bigF : bigF ≤ max w.dB w.dC := by omega
  set minCap1 := Imax + D / (bigF - Imax)
  have hmin1 : min w.dB w.dC ≤ minCap1 :=
    w.min_d_le_of_max_ge hdsum hbig2R hdsum3 hbigF_gt hmax_bigF
  set dbm1 := dsum - minCap1
  set minCap := if dbm1 > Imax then min minCap1 (Imax + D / (dbm1 - Imax)) else minCap1
  have hmin : min w.dB w.dC ≤ minCap := by
    dsimp only [minCap]
    split_ifs with hgt
    · refine le_min hmin1 (w.min_d_le_of_max_ge hdsum hbig2R hdsum3 hgt ?_)
      have : w.dB + w.dC = max w.dB w.dC + min w.dB w.dC := by omega
      omega
    · exact hmin1
  set dbm := dsum - minCap
  have h3 : ¬ (dbm ≤ 1) := by
    intro h
    rw [ite_eq_left h] at hdead
    exact Bool.false_ne_true hdead
  rw [ite_eq_right h3] at hdead
  have hdbm_gt1 : 1 < dbm := by omega
  have hmax_dbm : dbm ≤ max w.dB w.dC := by
    have : w.dB + w.dC = max w.dB w.dC + min w.dB w.dC := by omega
    omega
  set cLb := max c0 (((dbm - 1) * (dbm - 1) + w.R) / (w.R + 1))
  set dsum1 := 2 * D - w.R - w.r / (b0 - 1) - w.r / (cLb - 1)
  set dbm1' := max dbm (dsum1 - minCap)
  set O1 := (2 * w.R) / (dbm1' - 1)
  set ru1 := w.r - D + minCap + w.r / (cLb - 1)
  set ok1 := decide (dbm1' ≤ ru1 + 2 + O1) && decide (dbm1' ≤ w.n - b0 - 1)
  have h4 : ¬ (ok1 = true) := by
    intro h
    rw [ite_eq_left h] at hdead
    exact Bool.false_ne_true hdead
  rw [ite_eq_right h4] at hdead
  have hsq := w.sq_le_wout_ub
  -- Split on whether `dC ≤ dB` (refuted by `ok1 = false`) or `dB ≤ dC` (refuted by `ok2 = false`).
  rcases le_total w.dC w.dB with hle | hle
  · have hdB_dbm : dbm ≤ w.dB := by simpa [max_eq_left hle] using hmax_dbm
    have hdC_cap : w.dC ≤ minCap := by simpa [min_eq_right hle] using hmin
    have hcLb_le : cLb ≤ w.c := by
      refine max_le hc ?_
      have h1' : (dbm - 1) * (dbm - 1) ≤ w.c * (w.R + 1) := by
        have := Nat.mul_le_mul (show dbm - 1 ≤ w.dB - 1 by omega)
          (show dbm - 1 ≤ w.dB - 1 by omega)
        have hch : (w.c - w.h) * (w.R + 1) ≤ w.c * (w.R + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        exact (this.trans hsq.1).trans hch
      exact (Nat.div_le_iff_le_mul_add_pred (by omega)).2
        (by rw [Nat.add_sub_cancel, mul_comm (w.R + 1)]; exact Nat.add_le_add_right h1' w.R)
    have hdsum1 : dsum1 ≤ w.dB + w.dC := w.dsum_ge_two_cell hb0 (by omega) hb hcLb_le
    have hdB_dbm1' : dbm1' ≤ w.dB := max_le hdB_dbm (by omega)
    have hjoin : ∃ ob, (w.dB - 1) * ob ≤ 2 * w.R ∧ w.dB ≤ w.r - w.uC + 2 + ob := by
      rcases w.hcase with ⟨heq, h0 | h2R⟩ | ⟨_, hdB1, _⟩ | ⟨_, _, ob, _, h1', h2', _⟩ |
          ⟨_, _, ob, _, _, _, _, h1', _, _, _, _, _, h2', _, _, _⟩
      · omega
      · have hsq' : (w.dB - 1) * (w.dB - 1) ≤ 2 * w.R := by
          simpa [sq] using (le_max_left _ _).trans h2R
        have := isqrt7_ge (by have := w.hdB_D; have := w.hn65; omega) hsq'
        omega
      · omega
      · exact ⟨ob, h1', h2'⟩
      · exact ⟨ob, h1', h2'⟩
    obtain ⟨ob, hob1, hob2⟩ := hjoin
    have hob_le : ob ≤ O1 := by
      have h1' : (dbm1' - 1) * ob ≤ 2 * w.R :=
        (Nat.mul_le_mul_right ob (by omega)).trans hob1
      exact mul_le_div_iff (by omega) h1'
    have hru : w.r - w.uC ≤ ru1 := by
      have h1' := two_cell_ru_le w.h2Cu (by omega)
        (by have := w.huCR; have := w.hR; have := w.hr; omega) w.hdC_D
      have h2' : w.r / (w.c - 1) ≤ w.r / (cLb - 1) := div_mono_denom (by omega) (by omega)
      omega
    have hdB_n : dbm1' ≤ w.n - b0 - 1 := by have := w.hdB_ub; omega
    have hok1_true : ok1 = true := by
      dsimp only [ok1]
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨by omega, hdB_n⟩
    exact h4 hok1_true
  · have hdC_dbm : dbm ≤ w.dC := by simpa [max_eq_right hle] using hmax_dbm
    have hdB_cap : w.dB ≤ minCap := by simpa [min_eq_left hle] using hmin
    have hbLb_le : max b0 (((dbm - 1) * (dbm - 1) + w.R) / (w.R + 1)) ≤ w.b := by
      refine max_le hb ?_
      have h1' : (dbm - 1) * (dbm - 1) ≤ w.b * (w.R + 1) := by
        have := Nat.mul_le_mul (show dbm - 1 ≤ w.dC - 1 by omega)
          (show dbm - 1 ≤ w.dC - 1 by omega)
        have hbh : (w.b - w.h) * (w.R + 1) ≤ w.b * (w.R + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        exact (this.trans hsq.2).trans hbh
      exact (Nat.div_le_iff_le_mul_add_pred (by omega)).2
        (by rw [Nat.add_sub_cancel, mul_comm (w.R + 1)]; exact Nat.add_le_add_right h1' w.R)
    set bLb := max b0 (((dbm - 1) * (dbm - 1) + w.R) / (w.R + 1))
    set dsum2 := 2 * D - w.R - w.r / (bLb - 1) - w.r / (c0 - 1)
    have hdsum2 : dsum2 ≤ w.dB + w.dC := w.dsum_ge_two_cell (by omega) hc0 hbLb_le hc
    set dbm2' := max dbm (dsum2 - minCap)
    have hdC_dbm2' : dbm2' ≤ w.dC := max_le hdC_dbm (by omega)
    have hjoin : ∃ oc, (w.dC - 1) * oc ≤ 2 * w.R ∧ w.dC ≤ w.r - w.uB + 2 + oc := by
      rcases w.hcase with ⟨heq, h0 | h2R⟩ | ⟨_, _, oc, _, h1', h2', _⟩ | ⟨_, hdC1, _⟩ |
          ⟨_, _, _, oc, _, _, _, _, h1', _, _, _, _, _, h2', _, _⟩
      · omega
      · have hsq' : (w.dB - 1) * (w.dB - 1) ≤ 2 * w.R := by
          simpa [sq] using (le_max_left _ _).trans h2R
        have := isqrt7_ge (by have := w.hdB_D; have := w.hn65; omega) hsq'
        omega
      · exact ⟨oc, h1', h2'⟩
      · omega
      · exact ⟨oc, h1', h2'⟩
    obtain ⟨oc, hoc1, hoc2⟩ := hjoin
    have hoc_le : oc ≤ (2 * w.R) / (dbm2' - 1) := by
      have h1' : (dbm2' - 1) * oc ≤ 2 * w.R :=
        (Nat.mul_le_mul_right oc (by omega)).trans hoc1
      exact mul_le_div_iff (by omega) h1'
    have hru : w.r - w.uB ≤ w.r - D + minCap + w.r / (bLb - 1) := by
      have h1' := two_cell_ru_le w.h2Bu (by omega)
        (by have := w.huBR; have := w.hR; have := w.hr; omega) w.hdB_D
      have h2' : w.r / (w.b - 1) ≤ w.r / (bLb - 1) := div_mono_denom (by omega) (by omega)
      omega
    have hdC_n : dbm2' ≤ w.n - c0 - 1 := by have := w.hdC_ub; omega
    have hok2_true : (decide (dbm2' ≤ w.r - D + minCap + w.r / (bLb - 1) + 2 +
        (2 * w.R) / (dbm2' - 1)) && decide (dbm2' ≤ w.n - c0 - 1)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨by omega, hdC_n⟩
    change !(_ && _) = true at hdead
    rw [hok2_true] at hdead; simp at hdead

/-- Lower bound `projQ r l + projQ r (max vmin ((s + 1) / 2)) ≤ projQ r u + projQ r v`. -/
private theorem projQ_pair_le {r l vmin s u v : ℕ}
    (hlu : l ≤ u) (hlv : l ≤ v) (hv : vmin ≤ v) (hs : s ≤ u + v) :
    projQ r l + projQ r (max vmin ((s + 1) / 2)) ≤ projQ r u + projQ r v := by
  rcases le_total vmin ((s + 1) / 2) with hle | hle
  · rw [max_eq_right hle]
    rcases le_total u v with huv | hvu
    · exact Nat.add_le_add (projQ_mono hlu) (projQ_mono (by omega))
    · rw [add_comm (projQ r u)]
      exact Nat.add_le_add (projQ_mono hlv) (projQ_mono (by omega))
  · rw [max_eq_left hle]
    exact Nat.add_le_add (projQ_mono hlu) (projQ_mono hv)

/-- Lower bound `max (l * vmin) (if 2 * l ≤ s then l * (s - l) else l * l) ≤ u * v`. -/
private theorem prod_pair_le {l vmin s u v : ℕ}
    (hlu : l ≤ u) (hlv : l ≤ v) (hv : vmin ≤ v) (hs : s ≤ u + v) :
    max (l * vmin) (if s ≥ 2 * l then l * (s - l) else l * l) ≤ u * v := by
  refine max_le (Nat.mul_le_mul hlu hv) ?_
  split_ifs with h2l
  · have h1 : l * s ≤ u * v + l * l := by
      zify at hlu hlv hs ⊢; nlinarith only [hlu, hlv, hs]
    have h2 : l * (s - l) + l * l = l * s := by
      rw [← mul_add, Nat.sub_add_cancel (by omega)]
    omega
  · exact Nat.mul_le_mul hlu hlv

/-- Soundness of `checkPairCases` at a witness `(w.dB, w.dC)`. -/
private theorem checkPairCases_sound (w : Witness) {qB qC : ℕ}
    (hqB_le : qB ≤ projQ w.r w.uB + projQ w.r w.vB)
    (hqC_le : qC ≤ projQ w.r w.uC + projQ w.r w.vC)
    (hcases : checkPairCases (w.n + 1) w.R w.r (w.r / (w.b - 1)) (w.r / (w.c - 1))
      (w.n + w.h - w.b - w.c - 2) w.dB w.dC
      (max ((w.dB - 1) * (w.dB - 1)) (3 * w.dB))
      (if w.dB > 1 then min (w.n + w.h - w.b - w.c - 2) (2 * w.R / (w.dB - 1))
        else w.n + w.h - w.b - w.c - 2) qB qC = true) : False := by
  unfold checkPairCases at hcases
  dsimp only at hcases
  set D := w.n + 1
  set rB := w.r / (w.b - 1)
  set rC := w.r / (w.c - 1)
  set sRem := w.n + w.h - w.b - w.c - 2
  set mB := max ((w.dB - 1) * (w.dB - 1)) (3 * w.dB)
  set obB := if w.dB > 1 then min sRem (2 * w.R / (w.dB - 1)) else sRem
  set ocB := if w.dC > 1 then min sRem (2 * w.R / (w.dC - 1)) else sRem
  set IB := if w.dB + w.dC > 3 then min (min obB ocB) (2 * w.R / (w.dB + w.dC - 3))
    else min obB ocB
  set ok00 := (w.dB == w.dC) && ((w.dB == 0) || decide (mB ≤ 2 * w.R))
  set ok01 := decide (w.dC > 0) && decide (w.dB ≤ 1) &&
    decide (w.dC ≤ w.r - D + w.dB + rB + 2 + ocB) && decide ((w.dC - 1) * qB ≤ 2 * w.R)
  set ok10 := decide (w.dB > 0) && decide (w.dC ≤ 1) &&
    decide (w.dB ≤ w.r - D + w.dC + rC + 2 + obB) && decide ((w.dB - 1) * qC ≤ 2 * w.R)
  set ok11 := decide (w.dB > 0) && decide (w.dC > 0) && decide ((w.dB - IB) * (w.dC - IB) ≤ D) &&
    decide (w.dB ≤ w.r - D + w.dC + rC + 2 + obB) &&
    decide (w.dC ≤ w.r - D + w.dB + rB + 2 + ocB) &&
    decide ((w.dB - 1) * qC ≤ 2 * w.R) && decide ((w.dC - 1) * qB ≤ 2 * w.R)
  have hfalse : (ok00 || ok01 || ok10 || ok11) = false := by
    change !(ok00 || ok01 || ok10 || ok11) = true at hcases
    simpa [Bool.not_eq_true'] using hcases
  have hruB : w.r - w.uB ≤ w.r - D + w.dB + rB :=
    two_cell_ru_le w.h2Bu (by have := w.hb4; omega)
      (by have := w.huBR; have := w.hR; have := w.hr; omega) w.hdB_D
  have hruC : w.r - w.uC ≤ w.r - D + w.dC + rC :=
    two_cell_ru_le w.h2Cu (by have := w.hc5; omega)
      (by have := w.huCR; have := w.hR; have := w.hr; omega) w.hdC_D
  rcases w.hcase with ⟨heq, h0 | h2R⟩ | ⟨hdC0, hdB1, oc, hoc_s, hoc_R, hjoinC, hexC⟩ |
      ⟨hdB0, hdC1, ob, hob_s, hob_R, hjoinB, hexB⟩ |
      ⟨hdB0, hdC0, ob, oc, I, hob_s, hoc_s, hob_R, hoc_R, hIob, hIoc, hI_R, hprod,
        hjoinB, hjoinC, hexB, hexC⟩
  · have hok : ok00 = true := by
      dsimp only [ok00]; simp [← heq, h0]
    rw [hok] at hfalse; simp at hfalse
  · have h1 : (w.dB - 1) ^ 2 = (w.dB - 1) * (w.dB - 1) := sq _
    rw [h1] at h2R
    have hok : ok00 = true := by
      dsimp only [ok00, mB]; simp [← heq, h2R]
    rw [hok] at hfalse; simp at hfalse
  · have hoc_le : oc ≤ ocB := by
      dsimp only [ocB]; split_ifs with h1
      · exact le_min hoc_s (mul_le_div_iff (by omega) hoc_R)
      · exact hoc_s
    have hq_le : (w.dC - 1) * qB ≤ 2 * w.R := (Nat.mul_le_mul_left _ hqB_le).trans hexC
    have hdj : w.dC ≤ w.r - D + w.dB + rB + 2 + ocB := by
      clear hcases hfalse ok00 ok01 ok10 ok11 IB; omega
    have hok : ok01 = true := by
      dsimp only [ok01]; simp [hdC0, hdB1, hdj, hq_le]
    rw [hok] at hfalse; simp at hfalse
  · have hob_le : ob ≤ obB := by
      dsimp only [obB]; split_ifs with h1
      · exact le_min hob_s (mul_le_div_iff (by omega) hob_R)
      · exact hob_s
    have hq_le : (w.dB - 1) * qC ≤ 2 * w.R := (Nat.mul_le_mul_left _ hqC_le).trans hexB
    have hdj : w.dB ≤ w.r - D + w.dC + rC + 2 + obB := by
      clear hcases hfalse ok00 ok01 ok10 ok11 IB; omega
    have hok : ok10 = true := by
      dsimp only [ok10]; simp [hdB0, hdC1, hdj, hq_le]
    rw [hok] at hfalse; simp at hfalse
  · have hob_le : ob ≤ obB := by
      dsimp only [obB]; split_ifs with h1
      · exact le_min hob_s (mul_le_div_iff (by omega) hob_R)
      · exact hob_s
    have hoc_le : oc ≤ ocB := by
      dsimp only [ocB]; split_ifs with h1
      · exact le_min hoc_s (mul_le_div_iff (by omega) hoc_R)
      · exact hoc_s
    have hI_le : I ≤ IB := by
      have h0 : I ≤ min obB ocB := le_min (hIob.trans hob_le) (hIoc.trans hoc_le)
      dsimp only [IB]; split_ifs with h3
      · exact le_min h0 (mul_le_div_iff (by omega) (by simpa [mul_comm] using hI_R))
      · exact h0
    have hprod' : (w.dB - IB) * (w.dC - IB) ≤ D :=
      (Nat.mul_le_mul (Nat.sub_le_sub_left hI_le w.dB) (Nat.sub_le_sub_left hI_le w.dC)).trans hprod
    have hdjB : w.dB ≤ w.r - D + w.dC + rC + 2 + obB := by
      clear hcases hfalse ok00 ok01 ok10 ok11; omega
    have hdjC : w.dC ≤ w.r - D + w.dB + rB + 2 + ocB := by
      clear hcases hfalse ok00 ok01 ok10 ok11; omega
    have hqB_le' : (w.dC - 1) * qB ≤ 2 * w.R := (Nat.mul_le_mul_left _ hqB_le).trans hexC
    have hqC_le' : (w.dB - 1) * qC ≤ 2 * w.R := (Nat.mul_le_mul_left _ hqC_le).trans hexB
    have hok : ok11 = true := by
      dsimp only [ok11]; simp [hdB0, hdC0, hprod', hdjB, hdjC, hqC_le', hqB_le']
    rw [hok] at hfalse; simp at hfalse

/-- Soundness of `checkPair` at a witness `(w.dB, w.dC)`. -/
private theorem checkPair_sound (w : Witness)
    {sB lB : ℕ} (hsB_le : sB ≤ w.uB + w.vB) (hlB_u : lB ≤ w.uB) (hlB_v : lB ≤ w.vB)
    (hSC : 2 * w.r + (w.n + 1) - (w.c * (w.r + 2) + 1) / (w.c - 1) - w.dC ≤ w.uC + w.vC)
    (hcomb : w.R * ((w.b - w.h - 2) * w.WB + (w.c - w.h - 2) * w.WC) +
        2 * ((w.c - w.h - 2) - (w.b - w.h - 2)) * (w.uC * w.vC) ≤
      w.R * (((w.b - w.h - 2) * (w.c - w.h - 2) + 2 * (w.c - w.h - 2)) * w.R +
        2 * (w.b - w.h - 2) * (w.c - w.h - 2) + 2 * (w.b - w.h - 2) + 2 * (w.c - w.h - 2)))
    (hpair : checkPair (w.n + 1) w.R w.r (w.b - w.h - 2) (w.c - w.h - 2)
      (w.r / (w.b - 1)) (w.r / (w.c - 1))
      (2 * w.r + (w.n + 1) - (w.c * (w.r + 2) + 1) / (w.c - 1))
      (((w.b - w.h - 2) * (w.c - w.h - 2) + 2 * (w.c - w.h - 2)) * w.R +
        2 * (w.b - w.h - 2) * (w.c - w.h - 2) + 2 * (w.b - w.h - 2) + 2 * (w.c - w.h - 2))
      (w.R * (((w.b - w.h - 2) * (w.c - w.h - 2) + 2 * (w.c - w.h - 2)) * w.R +
        2 * (w.b - w.h - 2) * (w.c - w.h - 2) + 2 * (w.b - w.h - 2) + 2 * (w.c - w.h - 2)))
      (2 * (w.R * w.R) + ((w.c - w.h - 2) + 2) * w.R)
      (2 * (w.R * w.R) + ((w.b - w.h - 2) + 2) * w.R)
      (w.n + w.h - w.b - w.c - 2)
      (if w.n + w.h - w.b - w.c - 2 < 20 then 2 ^ (w.n + w.h - w.b - w.c - 2) else 0)
      w.dB (max ((w.dB - 1) * (w.dB - 1)) (3 * w.dB)) sB lB
      (if w.dB > 1 then min (w.n + w.h - w.b - w.c - 2) (2 * w.R / (w.dB - 1))
        else w.n + w.h - w.b - w.c - 2) w.dC = true) : False := by
  have hRpos : 0 < w.R := by have := w.h13; have := w.hk3; have := w.hR; omega
  have hc2 : 2 ≤ w.c := by have := w.hc5; omega
  have huCr : w.uC ≤ w.r := by have := w.huCR; have := w.hR; have := w.hr; omega
  have hvCr : w.vC ≤ w.r := by have := w.hvCR; have := w.hR; have := w.hr; omega
  have hcp_eq : w.c - w.h = (w.c - w.h - 2) + 2 := by have := w.hc5; have := w.hh1; omega
  have hbp_eq : w.b - w.h = (w.b - w.h - 2) + 2 := by have := w.hbh; omega
  have hcp1 : (w.c - w.h - 2) + 1 = w.c - 1 - w.h := by have := w.hc5; have := w.hh1; omega
  have hbp1 : (w.b - w.h - 2) + 1 = w.b - 1 - w.h := by have := w.hbh; omega
  set D := w.n + 1
  set bp := w.b - w.h - 2
  set cp := w.c - w.h - 2
  set rB := w.r / (w.b - 1)
  set rC := w.r / (w.c - 1)
  set SC0 := 2 * w.r + D - (w.c * (w.r + 2) + 1) / (w.c - 1)
  set rhs0 := (bp * cp + 2 * cp) * w.R + 2 * bp * cp + 2 * bp + 2 * cp
  set rhsComb := w.R * rhs0
  set rhsWBBase := 2 * (w.R * w.R) + (cp + 2) * w.R
  set rhsWCBase := 2 * (w.R * w.R) + (bp + 2) * w.R
  set sRem := w.n + w.h - w.b - w.c - 2
  set powRem := if sRem < 20 then 2 ^ sRem else 0
  set mB := max ((w.dB - 1) * (w.dB - 1)) (3 * w.dB)
  set ob := if w.dB > 1 then min sRem (2 * w.R / (w.dB - 1)) else sRem
  unfold checkPair at hpair
  set sC := max 2 (SC0 - w.dC)
  set lC := max 1 (max (D - w.dC - rC) (sC - w.R))
  have hsC_le : sC ≤ w.uC + w.vC := max_le (by linarith only [w.huC, w.hvC]) hSC
  have hlC_u : lC ≤ w.uC := max_le w.huC (max_le
    (two_cell_le w.h2Cu hc2 huCr w.hdC_D)
    (Nat.sub_le_of_le_add (by linarith only [hsC_le, w.hvCR])))
  have hlC_v : lC ≤ w.vC := max_le w.hvC (max_le
    (two_cell_le w.h2Cv hc2 hvCr w.hdC_D)
    (Nat.sub_le_of_le_add (by linarith only [hsC_le, w.huCR])))
  have hnot_l : ¬ (decide (lB + lC > w.R) || decide (sB + sC > 3 * w.R)) = true := by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    rintro (h | h)
    · linarith only [h, hlB_u, hlC_u, w.hX]
    · linarith only [h, hsB_le, hsC_le, w.hSsum]
  rw [ite_eq_right hnot_l] at hpair
  set vBmin := max lB (sB + lC - w.R)
  set vCmin := max lC (sC + lB - w.R)
  have hvB_ge : vBmin ≤ w.vB :=
    max_le hlB_v (Nat.sub_le_of_le_add (by linarith only [hsB_le, hlC_u, w.hX]))
  have hvC_ge : vCmin ≤ w.vC :=
    max_le hlC_v (Nat.sub_le_of_le_add (by linarith only [hsC_le, hlB_u, w.hX]))
  have hnot_v : ¬ (decide (vBmin > w.R) || decide (vCmin > w.R)) = true := by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    rintro (h | h)
    · linarith only [h, hvB_ge, w.hvBR]
    · linarith only [h, hvC_ge, w.hvCR]
  rw [ite_eq_right hnot_v] at hpair
  set mC := max ((w.dC - 1) * (w.dC - 1)) (3 * w.dC)
  set both := D - w.dB - w.dC
  have hWB_base : mB + both * (cp + 1) ≤ w.WB := by
    have h1 : (w.dB - 1) ^ 2 = (w.dB - 1) * (w.dB - 1) := sq _
    have hlowB := w.hlowB; dsimp only at hlowB; rw [h1, ← hcp1] at hlowB
    have h3 := Nat.mul_le_mul_left both (le_max_right (projQ w.r w.uB + projQ w.r w.vB) (cp + 1))
    exact (Nat.add_le_add (Nat.le_add_right mB _) h3).trans hlowB
  have hWC_base : mC + both * (bp + 1) ≤ w.WC := by
    have h1 : (w.dC - 1) ^ 2 = (w.dC - 1) * (w.dC - 1) := sq _
    have hlowC := w.hlowC; dsimp only at hlowC; rw [h1, ← hbp1] at hlowC
    have h3 := Nat.mul_le_mul_left both (le_max_right (projQ w.r w.uC + projQ w.r w.vC) (bp + 1))
    exact (Nat.add_le_add (Nat.le_add_right mC _) h3).trans hlowC
  have hnot_early : ¬ (bp * (mB + both * (cp + 1)) + cp * (mC + both * (bp + 1)) > rhs0) := by
    have h1 : w.R * (bp * (mB + both * (cp + 1)) + cp * (mC + both * (bp + 1))) ≤ w.R * rhs0 := by
      have hR := Nat.mul_le_mul_left w.R
        (Nat.add_le_add (Nat.mul_le_mul_left bp hWB_base) (Nat.mul_le_mul_left cp hWC_base))
      exact hR.trans ((Nat.le_add_right _ _).trans hcomb)
    exact Nat.not_lt.2 (Nat.le_of_mul_le_mul_left h1 hRpos)
  rw [ite_eq_right hnot_early] at hpair
  set vsumMin := max (vBmin + vCmin) (sB + sC - w.R)
  have hvsum_ge : vsumMin ≤ w.vB + w.vC :=
    max_le (Nat.add_le_add hvB_ge hvC_ge)
      (Nat.sub_le_of_le_add (by linarith only [hsB_le, hsC_le, w.hX]))
  have hnot_sh : ¬ (decide (vsumMin > w.R) && decide (powRem > 0) &&
      decide (max lB lC * (vsumMin - w.R) > powRem)) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    rintro ⟨⟨_, hpow⟩, hgt⟩
    have hs20 : sRem < 20 := by
      by_contra hge
      dsimp only [powRem] at hpow
      rw [ite_eq_right hge] at hpow
      exact Nat.lt_irrefl 0 hpow
    have hpeq : powRem = 2 ^ sRem := ite_eq_left hs20
    rw [hpeq] at hgt
    have h1 : lB * (vsumMin - w.R) ≤ 2 ^ sRem :=
      (Nat.mul_le_mul hlB_u (Nat.sub_le_sub_right hvsum_ge w.R)).trans w.hshB
    have h2 : lC * (vsumMin - w.R) ≤ 2 ^ sRem :=
      (Nat.mul_le_mul hlC_u (Nat.sub_le_sub_right hvsum_ge w.R)).trans
        (by simpa [add_comm w.vC w.vB] using w.hshC)
    rcases le_total lB lC with hle | hle
    · rw [max_eq_right hle] at hgt; exact Nat.not_lt.2 h2 hgt
    · rw [max_eq_left hle] at hgt; exact Nat.not_lt.2 h1 hgt
  rw [ite_eq_right hnot_sh] at hpair
  set qB := projQ w.r lB + projQ w.r (max vBmin ((sB + 1) / 2))
  set qC := projQ w.r lC + projQ w.r (max vCmin ((sC + 1) / 2))
  have hqB_le : qB ≤ projQ w.r w.uB + projQ w.r w.vB := projQ_pair_le hlB_u hlB_v hvB_ge hsB_le
  have hqC_le : qC ≤ projQ w.r w.uC + projQ w.r w.vC := projQ_pair_le hlC_u hlC_v hvC_ge hsC_le
  set PBlo := max (lB * vBmin) (if sB ≥ 2 * lB then lB * (sB - lB) else lB * lB)
  set PClo := max (lC * vCmin) (if sC ≥ 2 * lC then lC * (sC - lC) else lC * lC)
  have hPB_ge : PBlo ≤ w.uB * w.vB := prod_pair_le hlB_u hlB_v hvB_ge hsB_le
  have hPC_ge : PClo ≤ w.uC * w.vC := prod_pair_le hlC_u hlC_v hvC_ge hsC_le
  have hnot_PK : ¬ (PBlo + PClo > w.R * w.R) :=
    Nat.not_lt.2 ((Nat.add_le_add hPB_ge hPC_ge).trans w.hPK)
  rw [ite_eq_right hnot_PK] at hpair
  set WB := mB + (D - w.dB - both) * qB + both * max qB (cp + 1)
  set WC := mC + (D - w.dC - both) * qC + both * max qC (bp + 1)
  have hWB_ge : WB ≤ w.WB := by
    have h1 : (w.dB - 1) ^ 2 = (w.dB - 1) * (w.dB - 1) := sq _
    have h3 := Nat.mul_le_mul_left (D - w.dB - both) hqB_le
    have h4 := Nat.mul_le_mul_left both (max_le_max_right (cp + 1) hqB_le)
    have hlowB := w.hlowB; dsimp only at hlowB; rw [h1, ← hcp1] at hlowB
    exact (Nat.add_le_add (Nat.add_le_add_left h3 mB) h4).trans hlowB
  have hWC_ge : WC ≤ w.WC := by
    have h1 : (w.dC - 1) ^ 2 = (w.dC - 1) * (w.dC - 1) := sq _
    have h3 := Nat.mul_le_mul_left (D - w.dC - both) hqC_le
    have h4 := Nat.mul_le_mul_left both (max_le_max_right (bp + 1) hqC_le)
    have hlowC := w.hlowC; dsimp only at hlowC; rw [h1, ← hbp1] at hlowC
    exact (Nat.add_le_add (Nat.add_le_add_left h3 mC) h4).trans hlowC
  have hnot_comb : ¬ (w.R * (bp * WB + cp * WC) + 2 * (cp - bp) * PClo > rhsComb) := by
    have h1 := Nat.mul_le_mul_left w.R
      (Nat.add_le_add (Nat.mul_le_mul_left bp hWB_ge) (Nat.mul_le_mul_left cp hWC_ge))
    have h2 := Nat.mul_le_mul_left (2 * (cp - bp)) hPC_ge
    exact Nat.not_lt.2 ((Nat.add_le_add h1 h2).trans hcomb)
  rw [ite_eq_right hnot_comb] at hpair
  set PBhi := min (w.R * w.R - PClo) (w.R * (w.R - lC))
  set PChi := min (w.R * w.R - PBlo) (w.R * (w.R - lB))
  have hPB_le : w.uB * w.vB ≤ PBhi := by
    refine le_min (Nat.le_sub_of_add_le (by linarith only [w.hPK, hPC_ge])) ?_
    have hu : w.uB ≤ w.R - lC := Nat.le_sub_of_add_le (by linarith only [w.hX, hlC_u])
    have := Nat.mul_le_mul hu w.hvBR
    linarith only [this, mul_comm (w.R - lC) w.R]
  have hPC_le : w.uC * w.vC ≤ PChi := by
    refine le_min (Nat.le_sub_of_add_le (by linarith only [w.hPK, hPB_ge])) ?_
    have hu : w.uC ≤ w.R - lB := Nat.le_sub_of_add_le (by linarith only [w.hX, hlB_u])
    have := Nat.mul_le_mul hu w.hvCR
    linarith only [this, mul_comm (w.R - lB) w.R]
  have hnot_WB : ¬ (w.R * WB + 2 * PBlo > cp * PChi + rhsWBBase) := by
    have hmul : (cp + 2) * (w.uC * w.vC) = cp * (w.uC * w.vC) + 2 * (w.uC * w.vC) := by ring
    have hWB := w.hWB; rw [hcp_eq, hmul] at hWB
    have h2 := Nat.mul_le_mul_left w.R hWB_ge
    have h3 := Nat.mul_le_mul_left cp hPC_le
    exact Nat.not_lt.2 (by dsimp only [rhsWBBase]; linarith only [hWB, h2, h3, hPB_ge])
  have hnot_WC : ¬ (w.R * WC + 2 * PClo > bp * PBhi + rhsWCBase) := by
    have hmul : (bp + 2) * (w.uB * w.vB) = bp * (w.uB * w.vB) + 2 * (w.uB * w.vB) := by ring
    have hWC := w.hWC; rw [hbp_eq, hmul] at hWC
    have h2 := Nat.mul_le_mul_left w.R hWC_ge
    have h3 := Nat.mul_le_mul_left bp hPB_le
    exact Nat.not_lt.2 (by dsimp only [rhsWCBase]; linarith only [hWC, h2, h3, hPC_ge])
  rw [ite_eq_right hnot_WB, ite_eq_right hnot_WC] at hpair
  exact w.checkPairCases_sound hqB_le hqC_le hpair

/-- Soundness of `checkCell` when the skip condition `b - h - 2 < 3 ∧ 18 ≤ n` is false. -/
theorem checkCell_sound (w : Witness) (hactive : ¬ (w.b - w.h - 2 < 3 ∧ 18 ≤ w.n))
    (hcell : checkCell (w.n + 1) w.R w.r w.n w.b w.c w.h = true) : False := by
  unfold checkCell at hcell
  dsimp only at hcell
  have hnot_bc : ¬ (w.b + w.c > w.n - 2 + w.h) := by have := w.hsum_bc; omega
  have hnot_skip : ¬ (decide (w.b - w.h - 2 < 3) && decide (w.n ≥ 18)) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hactive
  rw [ite_eq_right hnot_bc, ite_eq_right hnot_skip] at hcell
  set D := w.n + 1
  set bp := w.b - w.h - 2
  set cp := w.c - w.h - 2
  set rB := w.r / (w.b - 1)
  set rC := w.r / (w.c - 1)
  set SB0 := 2 * w.r + D - (w.b * (w.r + 2) + 1) / (w.b - 1)
  set SC0 := 2 * w.r + D - (w.c * (w.r + 2) + 1) / (w.c - 1)
  set dsum := max (SB0 + SC0 - 3 * w.R) (2 * D - w.R - rB - rC)
  set ubB := min (w.n - w.b - 1) (1 + isqrt7 ((w.c - w.h) * (w.R + 1)))
  set ubC := min (w.n - w.c - 1) (1 + isqrt7 ((w.b - w.h) * (w.R + 1)))
  have hSB : SB0 - w.dB ≤ w.uB + w.vB := three_cell_le
    (by have := w.hr; simpa [D, show w.n + 1 + w.k = w.r + 2 by omega] using w.h3B)
    (by have := w.hb4; omega) (by have := w.huBR; have := w.hR; have := w.hr; omega)
    (by have := w.hvBR; have := w.hR; have := w.hr; omega) w.hdB_D
  have hSC : SC0 - w.dC ≤ w.uC + w.vC := three_cell_le
    (by have := w.hr; simpa [D, show w.n + 1 + w.k = w.r + 2 by omega] using w.h3C)
    (by have := w.hc5; omega) (by have := w.huCR; have := w.hR; have := w.hr; omega)
    (by have := w.hvCR; have := w.hR; have := w.hr; omega) w.hdC_D
  have hdsum : dsum ≤ w.dB + w.dC := by
    refine max_le ?_ (w.dsum_ge_two_cell (by have := w.hb4; omega) (by have := w.hc5; omega)
      le_rfl le_rfl)
    have := w.hSsum; omega
  have hsq := w.sq_le_wout_ub
  have hdB_le_ubB : w.dB ≤ ubB := by
    refine le_min w.hdB_ub ?_
    have := isqrt7_ge (by have := w.hdB_D; have := w.hn65; omega) hsq.1
    omega
  have hdC_le_ubC : w.dC ≤ ubC := by
    refine le_min w.hdC_ub ?_
    have := isqrt7_ge (by have := w.hdC_D; have := w.hn65; omega) hsq.2
    omega
  have hnot_ub : ¬ (ubB + ubC < dsum) := by omega
  rw [ite_eq_right hnot_ub] at hcell
  set minCap :=
    let s2R := isqrt7 (2 * w.R)
    if dsum > 2 * (1 + s2R) && dsum > 3 then
      let Imax := (2 * w.R) / (dsum - 3)
      let bigF := (dsum + 1) / 2
      if bigF > Imax then Imax + D / (bigF - Imax) else D
    else D
  have hminCap : min w.dB w.dC ≤ minCap := by
    dsimp only [minCap]
    split_ifs with h1 h2
    · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
      exact w.min_d_le_of_max_ge hdsum h1.1 h1.2 h2 (by omega)
    · have := w.hdB_D; omega
    · have := w.hdB_D; omega
  have hstepB := allRange_spec hcell (x := w.dB) (by omega) (by omega)
  have hbp2 : 2 ≤ bp := by have := w.hbh; omega
  have hbp_le_cp : bp ≤ cp := by have := w.hbc; have := w.hh1; omega
  have hcomb := both_atomic_comb_ceiling hbp2 hbp_le_cp w.hPK
    (by simpa [cp, show cp + 2 = w.c - w.h by have := w.hc5; have := w.hh1; omega] using w.hWB)
    (by simpa [bp, show bp + 2 = w.b - w.h by have := w.hbh; omega] using w.hWC)
  set rhs0 := (bp * cp + 2 * cp) * w.R + 2 * bp * cp + 2 * bp + 2 * cp
  have hcomb_eq : (bp * cp + 2 * cp) * (w.R * w.R) + (2 * bp * cp + 2 * bp + 2 * cp) * w.R =
      w.R * rhs0 := by dsimp only [rhs0]; ring
  rw [hcomb_eq] at hcomb
  set mB := max ((w.dB - 1) * (w.dB - 1)) (3 * w.dB)
  have hmB_le : mB ≤ w.WB := by
    have h1 : (w.dB - 1) ^ 2 = (w.dB - 1) * (w.dB - 1) := sq _
    have hlowB := w.hlowB; dsimp only at hlowB; rw [h1] at hlowB
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hlowB)
  have hnot_mB : ¬ (bp * mB > rhs0) := by
    have h1 : w.R * (bp * mB) ≤ w.R * rhs0 := by
      have hm := Nat.mul_le_mul_left bp hmB_le
      have hR := Nat.mul_le_mul_left w.R (hm.trans (Nat.le_add_right _ (cp * w.WC)))
      exact hR.trans ((Nat.le_add_right _ _).trans hcomb)
    have := Nat.le_of_mul_le_mul_left h1 (by have := w.h13; have := w.hk3; have := w.hR; omega)
    omega
  rw [ite_eq_right hnot_mB] at hstepB
  set dChi := if w.dB ≤ minCap then ubC else min ubC minCap
  have hdC_le_dChi : w.dC ≤ dChi := by
    dsimp only [dChi]; split_ifs with h1
    · exact hdC_le_ubC
    · exact le_min hdC_le_ubC (by omega)
  have hstepC := allRange_spec hstepB (x := w.dC) (by omega) (by omega)
  set sB := max 2 (SB0 - w.dB)
  set lB := max 1 (max (D - w.dB - rB) (sB - w.R))
  have hsB_le : sB ≤ w.uB + w.vB := max_le (by have := w.huB; have := w.hvB; omega) hSB
  have hlB_u : lB ≤ w.uB := max_le w.huB (max_le
    (two_cell_le w.h2Bu (by have := w.hb4; omega)
      (by have := w.huBR; have := w.hR; have := w.hr; omega) w.hdB_D)
    (by have := w.hvBR; omega))
  have hlB_v : lB ≤ w.vB := max_le w.hvB (max_le
    (two_cell_le w.h2Bv (by have := w.hb4; omega)
      (by have := w.hvBR; have := w.hR; have := w.hr; omega) w.hdB_D)
    (by have := w.huBR; omega))
  exact w.checkPair_sound hsB_le hlB_u hlB_v hSC hcomb hstepC

theorem checkC_sound (w : Witness) {b0 c0 fuel : ℕ}
    (hb0 : 2 ≤ b0) (hc0 : 2 ≤ c0) (hb : b0 = w.b) (hc_lo : c0 ≤ w.c)
    (hc_hi : w.c < c0 + fuel) (hactive : ¬ (w.b - w.h - 2 < 3 ∧ 18 ≤ w.n))
    (hchk : checkC (w.n + 1) w.R w.r w.n b0 c0 fuel = true) : False := by
  induction fuel generalizing c0 with
  | zero => omega
  | succ fuel ih =>
    unfold checkC at hchk
    split_ifs at hchk with hdead
    · exact w.suffixDead_sound hb0 hc0 (by omega) hc_lo hdead
    · rw [Bool.and_eq_true, Bool.and_eq_true] at hchk
      rcases (show w.c = c0 ∨ c0 + 1 ≤ w.c by omega) with rfl | hgt
      · subst hb
        rcases (show w.h = 0 ∨ w.h = 1 by have := w.hh1; omega) with hh | hh
        · exact w.checkCell_sound hactive (by simpa [hh] using hchk.1.1)
        · exact w.checkCell_sound hactive (by simpa [hh] using hchk.1.2)
      · exact ih (by omega) hgt (by omega) hchk.2

theorem checkB_sound (w : Witness) {b0 fuel : ℕ}
    (hb0 : 2 ≤ b0) (hb_lo : b0 ≤ w.b) (hb_hi : w.b < b0 + fuel)
    (hactive : ¬ (w.b - w.h - 2 < 3 ∧ 18 ≤ w.n))
    (hchk : checkB (w.n + 1) w.R w.r w.n b0 fuel = true) : False := by
  induction fuel generalizing b0 with
  | zero => omega
  | succ fuel ih =>
    unfold checkB at hchk
    split_ifs at hchk with hdead
    · exact w.suffixDead_sound hb0 hb0 hb_lo (hb_lo.trans w.hbc) hdead
    · rw [Bool.and_eq_true] at hchk
      rcases (show w.b = b0 ∨ b0 + 1 ≤ w.b by omega) with rfl | hgt
      · refine w.checkC_sound hb0 hb0 rfl w.hbc ?_ hactive hchk.1
        have := w.hsum_bc; have := w.hh1; omega
      · exact ih (by omega) hgt (by omega) hchk.2

/-- **Main certificate soundness for `b = 4, h = 0, c ≥ 5, 13 ≤ n ≤ 17`.** -/
theorem absurd_b4_13_17 (w : Witness) (hb4 : w.b = 4) (hh0 : w.h = 0) (hn17 : w.n ≤ 17) :
    False := by
  have h1 := allRange_spec cert_b4_13_17 (x := w.n) w.h13 (by omega)
  rw [Bool.and_eq_true] at h1
  have hB4 : checkB4 w.k w.n = true := by
    rcases (show w.k = 3 ∨ w.k = 4 by have := w.hk3; have := w.hk4; omega) with hk | hk
    · rw [hk]; exact h1.1
    · rw [hk]; exact h1.2
  unfold checkB4 at hB4
  have hcell := allRange_spec hB4 (x := w.c) w.hc5 (by have := w.hsum_bc; omega)
  have hR_eq : w.n + w.k - 2 = w.R := by have := w.hR; omega
  have hr_eq : w.n + w.k - 1 = w.r := by have := w.hr; omega
  rw [hR_eq, hr_eq, ← hb4, ← hh0] at hcell
  exact w.checkCell_sound (by omega) hcell

/-- **Main certificate soundness for `b ≥ 5, c ≥ 5, 13 ≤ n ≤ 65`**
(excluding `b - h = 4, n ≥ 18`). -/
theorem absurd_ge5_13_65 (w : Witness) (hb5 : 5 ≤ w.b)
    (hactive : ¬ (w.b - w.h - 2 < 3 ∧ 18 ≤ w.n)) : False := by
  have hN : checkN w.k w.n = true := by
    have hboth : (checkN 3 w.n && checkN 4 w.n) = true := by
      have h13 := w.h13; have h65 := w.hn65
      by_cases h16 : w.n ≤ 16
      · exact allRange_spec cert_ge5_13_16 h13 (by omega)
      by_cases h20 : w.n ≤ 20
      · exact allRange_spec cert_ge5_17_20 (by omega) (by omega)
      by_cases h24 : w.n ≤ 24
      · exact allRange_spec cert_ge5_21_24 (by omega) (by omega)
      by_cases h28 : w.n ≤ 28
      · exact allRange_spec cert_ge5_25_28 (by omega) (by omega)
      by_cases h32 : w.n ≤ 32
      · exact allRange_spec cert_ge5_29_32 (by omega) (by omega)
      by_cases h36 : w.n ≤ 36
      · exact allRange_spec cert_ge5_33_36 (by omega) (by omega)
      by_cases h40 : w.n ≤ 40
      · exact allRange_spec cert_ge5_37_40 (by omega) (by omega)
      by_cases h44 : w.n ≤ 44
      · exact allRange_spec cert_ge5_41_44 (by omega) (by omega)
      by_cases h50 : w.n ≤ 50
      · exact allRange_spec cert_ge5_45_50 (by omega) (by omega)
      by_cases h57 : w.n ≤ 57
      · exact allRange_spec cert_ge5_51_57 (by omega) (by omega)
      · exact allRange_spec cert_ge5_58_65 (by omega) (by omega)
    rw [Bool.and_eq_true] at hboth
    rcases (show w.k = 3 ∨ w.k = 4 by have := w.hk3; have := w.hk4; omega) with hk | hk
    · rw [hk]; exact hboth.1
    · rw [hk]; exact hboth.2
  unfold checkN at hN
  have hR_eq : w.n + w.k - 2 = w.R := by have := w.hR; omega
  have hr_eq : w.n + w.k - 1 = w.r := by have := w.hr; omega
  rw [hR_eq, hr_eq] at hN
  refine w.checkB_sound (by omega) hb5 ?_ hactive hN
  have := w.hbc; have := w.hsum_bc; have := w.hh1; omega

end Witness

end BothAtomicCert

end FranklHeightSix
