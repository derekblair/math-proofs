import MathProofs.FranklHeightSix.Band.Incomparable.BothAtomicCert

/-!
# Pure kernel `rfl` certificates for the `n = 12` `TwoZero` residual cases

Discharges the three finite `n = 12`, `k ∈ {3, 4}` `TwoZero` subcases purely by kernel `rfl`
evaluation under default heartbeats:

* `TwelveCert.nested_atomic_twelve_absurd`: nested atomic `E' ⊂ E` (`3 ≤ b ≤ 9, 1 ≤ q ≤ 4`);
* `TwelveCert.one_attached_twelve_absurd`: incomparable one-attached (`b ∈ {3, 4}, c ≥ 4`);
* `TwelveCert.both_atomic_twelve_absurd`: incomparable both-atomic (`3 ≤ b ≤ c, 4 ≤ c, h ≤ 1`).
-/

namespace FranklHeightSix

namespace TwelveCert

open BothAtomicCert

private theorem mul_le_div_iff {a b c : ℕ} (hb : 0 < b) (h : b * a ≤ c) : a ≤ c / b :=
  (Nat.le_div_iff_mul_le hb).2 (by simpa [mul_comm] using h)

/-! ### 1. Nested atomic at `n = 12` -/

def checkNestedAtomicPair (k b q U V : ℕ) : Bool :=
  let R := 10 + k
  let r := 11 + k
  let q1 := projQ r U
  let q2 := projQ r V
  if q2 > q1 then true
  else
    let pLmax := ((12 - b - q) * (12 - b - q)) / 4
    if R * 148 > 3 * ((b - 2) * (U * V) + q * pLmax + 2 * (R * R) + R * (2 * b + q)) then true
    else if q * pLmax + 2 * (R * R) + q * R < 2 * (U * V) then true
    else
      let WBmax := (q * pLmax + 2 * (R * R) + q * R - 2 * (U * V)) / R
      allRange 0 (12 - b) fun d =>
        if (b - 1) * (r - U + (r - V) + (13 - d)) > b * (14 + k) then true
        else if (b - 1) * (r - V + (13 - d)) > b * r then true
        else if r + 2 + (12 - b - q) < (d - 1) + (U + V) then true
        else
          let Fmax := min (13 - d) (r + 2 + (12 - b - q) - (d - 1) - (U + V))
          let mB := max ((d - 1) * (d - 1)) (3 * d)
          let aNon := q1 + q2 + (q - 2)
          let aFull := (q1 - 1) + (q2 - 1) + q
          let Fbest := if aFull < aNon then Fmax else 0
          let WBmin := mB + (13 - d - Fbest) * aNon + Fbest * aFull
          decide (WBmin > WBmax)

def checkNestedAtomic (k : ℕ) : Bool :=
  let r := 11 + k
  allRange 3 7 fun b =>
    allRange 1 4 fun q =>
      if b + q + 2 > 12 then true
      else allRange 1 r fun U => allRange 1 r fun V => checkNestedAtomicPair k b q U V

theorem cert_nested_atomic_3 : checkNestedAtomic 3 = true := rfl
theorem cert_nested_atomic_4 : checkNestedAtomic 4 = true := rfl

theorem nested_atomic_twelve_absurd {k b q U V d Ffull pL W WB : ℕ}
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hb3 : 3 ≤ b) (hq1 : 1 ≤ q) (hq4 : q ≤ 4)
    (hbq : b + q + 2 ≤ 12) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hU : U ≤ 11 + k) (hV : V ≤ 11 + k)
    (hqle : projQ (11 + k) V ≤ projQ (11 + k) U) (hd : d + b + 1 ≤ 12) (hFle : Ffull ≤ 13 - d)
    (hpL : 4 * pL ≤ (12 - b - q) ^ 2) (hVau : 148 ≤ 3 * W)
    (hW : (10 + k) * W + 2 * (U * V) ≤
      b * (U * V) + q * pL + (10 + k) * (10 + k) * 2 + (10 + k) * (2 * b + q))
    (hWB : (10 + k) * WB + 2 * (U * V) ≤ q * pL + (10 + k) * (10 + k) * 2 + q * (10 + k))
    (hinc : (b - 1) * ((11 + k) - U + ((11 + k) - V) + (13 - d)) ≤ b * (14 + k))
    (hcapV : (b - 1) * ((11 + k) - V + (13 - d)) ≤ b * (11 + k))
    (hqf : Ffull + (d - 1) + (U + V) ≤ (11 + k) + 2 + (12 - b - q))
    (hlow : max ((d - 1) ^ 2) (3 * d) +
      (13 - d - Ffull) * (projQ (11 + k) U + projQ (11 + k) V + (q - 2)) +
      Ffull * ((projQ (11 + k) U - 1) + (projQ (11 + k) V - 1) + q) ≤ WB) : False := by
  have hcert : checkNestedAtomic k = true := by
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · exact cert_nested_atomic_3
    · exact cert_nested_atomic_4
  unfold checkNestedAtomic at hcert
  have h1 := allRange_spec hcert (x := b) hb3 (by omega)
  have h2 := allRange_spec h1 (x := q) hq1 (by omega)
  rw [ite_eq_right (show ¬ (b + q + 2 > 12) by omega)] at h2
  have h3 := allRange_spec h2 (x := U) hU1 (by omega)
  have h4 := allRange_spec h3 (x := V) hV1 (by omega)
  unfold checkNestedAtomicPair at h4
  dsimp only at h4
  set R := 10 + k
  set r := 11 + k
  set q1 := projQ r U
  set q2 := projQ r V
  rw [ite_eq_right (show ¬ (q2 > q1) by omega)] at h4
  set pLmax := ((12 - b - q) * (12 - b - q)) / 4
  have hpL_le : pL ≤ pLmax := mul_le_div_iff (by norm_num) (by simpa [sq] using hpL)
  have hnotW : ¬ (R * 148 > 3 * ((b - 2) * (U * V) + q * pLmax + 2 * (R * R) + R * (2 * b + q))) :=
    Nat.not_lt.2 (by
      have h1' := Nat.mul_le_mul_left R hVau
      have h2' := Nat.mul_le_mul_left q hpL_le
      have hb2 : b * (U * V) = (b - 2) * (U * V) + 2 * (U * V) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      nlinarith only [h1', h2', hW, hb2])
  have hnotUV : ¬ (q * pLmax + 2 * (R * R) + q * R < 2 * (U * V)) :=
    Nat.not_lt.2 (by
      have h2' := Nat.mul_le_mul_left q hpL_le
      nlinarith only [hWB, h2'])
  rw [ite_eq_right hnotW, ite_eq_right hnotUV] at h4
  have hWB_le : WB ≤ (q * pLmax + 2 * (R * R) + q * R - 2 * (U * V)) / R :=
    mul_le_div_iff (by omega) (by
      have h2' := Nat.mul_le_mul_left q hpL_le
      have hsub : q * pLmax + 2 * (R * R) + q * R - 2 * (U * V) + 2 * (U * V) =
          q * pLmax + 2 * (R * R) + q * R := Nat.sub_add_cancel (Nat.not_lt.1 hnotUV)
      nlinarith only [hWB, h2', hsub])
  have h5 := allRange_spec h4 (x := d) (Nat.zero_le d) (by omega)
  rw [ite_eq_right (show ¬ ((b - 1) * (r - U + (r - V) + (13 - d)) > b * (14 + k)) by omega),
    ite_eq_right (show ¬ ((b - 1) * (r - V + (13 - d)) > b * r) by omega),
    ite_eq_right (show ¬ (r + 2 + (12 - b - q) < (d - 1) + (U + V)) by omega)] at h5
  rw [decide_eq_true_eq] at h5
  set Fmax := min (13 - d) (r + 2 + (12 - b - q) - (d - 1) - (U + V))
  have hF_le : Ffull ≤ Fmax := le_min hFle (by omega)
  set aNon := q1 + q2 + (q - 2)
  set aFull := (q1 - 1) + (q2 - 1) + q
  have hsq_eq : (d - 1) ^ 2 = (d - 1) * (d - 1) := sq _
  rw [hsq_eq] at hlow
  have hmin_le : (13 - d - (if aFull < aNon then Fmax else 0)) * aNon +
      (if aFull < aNon then Fmax else 0) * aFull ≤ (13 - d - Ffull) * aNon + Ffull * aFull := by
    split_ifs with hlt
    · have hFmax_le : Fmax ≤ 13 - d := min_le_left _ _
      have h1' : (13 - d - Fmax) + (Fmax - Ffull) = 13 - d - Ffull := by omega
      have h2' : Ffull + (Fmax - Ffull) = Fmax := by omega
      have h3' := Nat.mul_le_mul_left (Fmax - Ffull) (Nat.le_of_lt hlt)
      nlinarith only [h1', h2', h3']
    · have hge : aNon ≤ aFull := Nat.not_lt.1 hlt
      have h1' : (13 - d - Ffull) + Ffull = 13 - d := by omega
      have h3' := Nat.mul_le_mul_left Ffull hge
      simp only [Nat.sub_zero, zero_mul, add_zero]
      nlinarith only [h1', h3']
  omega

/-! ### 2. Incomparable one-attached at `n = 12` -/

def checkOneAttachedPair (k b c uC vC : ℕ) : Bool :=
  let R := 10 + k
  let r := 11 + k
  let q1 := projQ r uC
  let q2 := projQ r vC
  if q1 > q2 then true
  else
    let PBmax := ((12 - b) * (12 - b)) / 4
    let PC := uC * vC
    if (b - 2) * PBmax + 2 * (R * R) + b * R < 2 * PC then true
    else if R * 149 > 3 * ((b - 2) * PBmax + (c - 2) * PC + 2 * (R * R) + R * (b + c)) then true
    else
      let WCmax := ((b - 2) * PBmax + 2 * (R * R) + b * R - 2 * PC) / R
      let Wmax := ((b - 2) * PBmax + (c - 2) * PC + 2 * (R * R) + R * (b + c)) / R
      allRange 0 (12 - c) fun dC =>
        if (c - 1) * (r - uC + (r - vC) + (13 - dC)) > c * (13 + k) + 1 then true
        else if (c - 1) * (r - uC + (13 - dC)) > c * r then true
        else
          let mC := max ((dC - 1) * (dC - 1)) (3 * dC)
          let WCmin := mC + (13 - dC) * (q1 + q2)
          decide (WCmin > WCmax || WCmin + (c - 1) * (13 - dC) > Wmax)

def checkOneAttached (k : ℕ) : Bool :=
  let r := 11 + k
  allRange 3 2 fun b =>
    allRange 4 8 fun c =>
      allRange 1 r fun uC => allRange 1 r fun vC => checkOneAttachedPair k b c uC vC

theorem cert_one_attached_3 : checkOneAttached 3 = true := rfl
theorem cert_one_attached_4 : checkOneAttached 4 = true := rfl

theorem one_attached_twelve_absurd {k b c uC vC dC PB W WC : ℕ}
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hb3 : 3 ≤ b) (hb4 : b ≤ 4) (hc4 : 4 ≤ c) (hc11 : c ≤ 11)
    (hu1 : 1 ≤ uC) (hv1 : 1 ≤ vC) (hu : uC ≤ 11 + k) (hv : vC ≤ 11 + k)
    (hqle : projQ (11 + k) uC ≤ projQ (11 + k) vC) (hdC : dC + c + 1 ≤ 12)
    (hPB : 4 * PB ≤ (12 - b) ^ 2) (hV : 149 ≤ 3 * W)
    (hW : (10 + k) * W + 2 * (PB + uC * vC) ≤
      b * PB + c * (uC * vC) + (10 + k) * (10 + k) * 2 + (10 + k) * (b + c))
    (hWC : (10 + k) * WC + 2 * (PB + uC * vC) ≤
      b * PB + (10 + k) * (10 + k) * 2 + (10 + k) * b)
    (hinc : (c - 1) * ((11 + k) - uC + ((11 + k) - vC) + (13 - dC)) ≤ c * (13 + k) + 1)
    (hcapU : (c - 1) * ((11 + k) - uC + (13 - dC)) ≤ c * (11 + k))
    (hlow : max ((dC - 1) ^ 2) (3 * dC) + (13 - dC) * (projQ (11 + k) uC + projQ (11 + k) vC) ≤ WC)
    (hWlo : WC + (c - 1) * (13 - dC) ≤ W) : False := by
  have hcert : checkOneAttached k = true := by
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    · exact cert_one_attached_3
    · exact cert_one_attached_4
  unfold checkOneAttached at hcert
  have h1 := allRange_spec hcert (x := b) hb3 (by omega)
  have h2 := allRange_spec h1 (x := c) hc4 (by omega)
  have h3 := allRange_spec h2 (x := uC) hu1 (by omega)
  have h4 := allRange_spec h3 (x := vC) hv1 (by omega)
  unfold checkOneAttachedPair at h4
  dsimp only at h4
  set R := 10 + k
  set r := 11 + k
  rw [ite_eq_right (show ¬ (projQ r uC > projQ r vC) by omega)] at h4
  set PBmax := ((12 - b) * (12 - b)) / 4
  have hPB_le : PB ≤ PBmax := mul_le_div_iff (by norm_num) (by simpa [sq] using hPB)
  have hb2 : b * PB = (b - 2) * PB + 2 * PB := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hc2 : c * (uC * vC) = (c - 2) * (uC * vC) + 2 * (uC * vC) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hPBm : (b - 2) * PB ≤ (b - 2) * PBmax := Nat.mul_le_mul_left _ hPB_le
  have hnotPC : ¬ ((b - 2) * PBmax + 2 * (R * R) + b * R < 2 * (uC * vC)) :=
    Nat.not_lt.2 (by nlinarith only [hWC, hb2, hPBm])
  have hnotV : ¬ (R * 149 > 3 * ((b - 2) * PBmax + (c - 2) * (uC * vC) + 2 * (R * R) +
      R * (b + c))) := Nat.not_lt.2 (by
    have hV' := Nat.mul_le_mul_left R hV
    nlinarith only [hV', hW, hb2, hc2, hPBm])
  rw [ite_eq_right hnotPC, ite_eq_right hnotV] at h4
  have hWC_le : WC ≤ ((b - 2) * PBmax + 2 * (R * R) + b * R - 2 * (uC * vC)) / R :=
    mul_le_div_iff (by omega) (by
      have hsub : (b - 2) * PBmax + 2 * (R * R) + b * R - 2 * (uC * vC) + 2 * (uC * vC) =
          (b - 2) * PBmax + 2 * (R * R) + b * R := Nat.sub_add_cancel (Nat.not_lt.1 hnotPC)
      nlinarith only [hWC, hb2, hPBm, hsub])
  have hW_le : W ≤ ((b - 2) * PBmax + (c - 2) * (uC * vC) + 2 * (R * R) + R * (b + c)) / R :=
    mul_le_div_iff (by omega) (by nlinarith only [hW, hb2, hc2, hPBm])
  have h5 := allRange_spec h4 (x := dC) (Nat.zero_le dC) (by omega)
  rw [ite_eq_right (show ¬ ((c - 1) * (r - uC + (r - vC) + (13 - dC)) > c * (13 + k) + 1) by omega),
    ite_eq_right (show ¬ ((c - 1) * (r - uC + (13 - dC)) > c * r) by omega)] at h5
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h5
  have hsq_eq : (dC - 1) ^ 2 = (dC - 1) * (dC - 1) := sq _
  rw [hsq_eq] at hlow
  rcases h5 with hgt | hgt <;> omega

/-! ### 3. Incomparable both-atomic at `n = 12` -/

def checkBothAtomicVC (R r b c h sRem dB dC mB mC both uC PB WB vC : ℕ) : Bool :=
  let R2 := R * R
  let PC := uC * vC
  let qC := projQ r uC + projQ r vC
  let WC := mC + (13 - dC - both) * qC + both * max qC (b - 1 - h)
  decide (R * WC + 2 * PC > (b - h - 2) * PB + 2 * R2 + (b - h) * R ||
    R * WB + 2 * PB > (c - h - 2) * PC + 2 * R2 + (c - h) * R ||
    R * 149 > 3 * ((b - 2) * PB + (c - 2) * PC + 2 * R2 + R * (b + c)) ||
    ((dB ≥ sRem + 3 || dC ≥ sRem + 3) &&
      R * (mB + mC + 3 * both) > (b - 2) * PB + (c - 2) * PC + 2 * R2 + R * (b + c)))

def checkBothAtomicVB (R r b c h sRem dB dC mB mC both uB uC qBu vClo vChi vmaxsum
    PClo WC0 vB : ℕ) : Bool :=
  let R2 := R * R
  let PB := uB * vB
  let vChi2 := min vChi (min (vmaxsum - vB) ((R2 - PB) / uC))
  if vChi2 < vClo then true
  else
    let qB := qBu + projQ r vB
    let WB := mB + (13 - dB - both) * qB + both * max qB (c - 1 - h)
    let PChi2 := uC * vChi2
    if R * WB + 2 * PB > (c - h - 2) * PChi2 + 2 * R2 + (c - h) * R then true
    else if R * WC0 + 2 * PClo > (b - h - 2) * PB + 2 * R2 + (b - h) * R then true
    else if R * 149 > 3 * ((b - 2) * PB + (c - 2) * PChi2 + 2 * R2 + R * (b + c)) then true
    else if (dB ≥ sRem + 3 || dC ≥ sRem + 3) &&
        R * (mB + mC + 3 * both) > (b - 2) * PB + (c - 2) * PChi2 + 2 * R2 + R * (b + c) then true
    else
      allRange vClo (vChi2 + 1 - vClo) fun vC =>
        checkBothAtomicVC R r b c h sRem dB dC mB mC both uC PB WB vC

def checkBothAtomicUV (R r b c h sRem powRem dB dC mB mC sB sC lB lC both : ℕ) : Bool :=
  let R2 := R * R
  allRange lB (R - lC + 1 - lB) fun uB =>
    let vBlo := max lB (sB - uB)
    if vBlo > R then true
    else
      let qBu := projQ r uB
      allRange lC (R - uB + 1 - lC) fun uC =>
        let vClo := max lC (sC - uC)
        if vClo > R then true
        else
          let PBlo := uB * vBlo
          let PClo := uC * vClo
          if PBlo + PClo > R2 then true
          else
            let vmaxsum := R + powRem / max uB uC
            if vBlo + vClo > vmaxsum then true
            else
              let vBhi := min R (min (vmaxsum - vClo) ((R2 - PClo) / uB))
              let vChi := min R (min (vmaxsum - vBlo) ((R2 - PBlo) / uC))
              if vBhi < vBlo || vChi < vClo then true
              else
                let PBhi := uB * vBhi
                let PChi := uC * vChi
                let qB0 := qBu + projQ r vBlo
                let qC0 := projQ r uC + projQ r vClo
                let WB0 := mB + (13 - dB - both) * qB0 + both * max qB0 (c - 1 - h)
                let WC0 := mC + (13 - dC - both) * qC0 + both * max qC0 (b - 1 - h)
                let sumMax := min R2 (PBhi + PChi)
                let linMax := (b - 2) * sumMax + (c - b) * PChi
                if R * WB0 + 2 * PBlo > (c - h - 2) * PChi + 2 * R2 + (c - h) * R then true
                else if R * WC0 + 2 * PClo > (b - h - 2) * PBhi + 2 * R2 + (b - h) * R then true
                else if R * 149 > 3 * (linMax + 2 * R2 + R * (b + c)) then true
                else if (dB ≥ sRem + 3 || dC ≥ sRem + 3) &&
                    R * (mB + mC + 3 * both) > linMax + 2 * R2 + R * (b + c) then true
                else
                  allRange vBlo (vBhi + 1 - vBlo) fun vB =>
                    checkBothAtomicVB R r b c h sRem dB dC mB mC both uB uC qBu vClo vChi vmaxsum
                      PClo WC0 vB

def checkBothAtomicCell (k b c h : ℕ) : Bool :=
  if b + c > 10 + h then true
  else
    let R := 10 + k
    let r := 11 + k
    let sRem := 10 + h - b - c
    let powRem := 2 ^ sRem
    let rB := r / (b - 1)
    let rC := r / (c - 1)
    let SB0 := 2 * r + 13 - (b * (r + 2) + 1) / (b - 1)
    let SC0 := 2 * r + 13 - (c * (r + 2) + 1) / (c - 1)
    let dsum := max (SB0 + SC0 - 3 * R) (26 - R - rB - rC)
    allRange 0 (12 - b) fun dB =>
      let mB := max ((dB - 1) * (dB - 1)) (3 * dB)
      if mB > (c - h) * (R + 1) then true
      else
        let sB := max 2 (SB0 - dB)
        let lB := max 1 (max (13 - dB - rB) (sB - R))
        allRange (dsum - dB) (12 - c - (dsum - dB)) fun dC =>
          let mC := max ((dC - 1) * (dC - 1)) (3 * dC)
          if mC > (b - h) * (R + 1) then true
          else
            let sC := max 2 (SC0 - dC)
            let lC := max 1 (max (13 - dC - rC) (sC - R))
            if lB + lC > R || sB + sC > 3 * R then true
            else
              let both := 13 - dB - dC
              checkBothAtomicUV R r b c h sRem powRem dB dC mB mC sB sC lB lC both

def checkBothAtomic (k : ℕ) : Bool :=
  allRange 3 4 fun b =>
    allRange (max 4 b) (12 - max 4 b) fun c =>
      checkBothAtomicCell k b c 0 && checkBothAtomicCell k b c 1

theorem cert_both_atomic_3 : checkBothAtomic 3 = true := rfl
theorem cert_both_atomic_4_b3 :
    allRange 4 8 (fun c => checkBothAtomicCell 4 3 c 0 && checkBothAtomicCell 4 3 c 1) = true := rfl
theorem cert_both_atomic_4_b4 :
    allRange 4 8 (fun c => checkBothAtomicCell 4 4 c 0 && checkBothAtomicCell 4 4 c 1) = true := rfl
theorem cert_both_atomic_4_b5 :
    allRange 5 7 (fun c => checkBothAtomicCell 4 5 c 0 && checkBothAtomicCell 4 5 c 1) = true := rfl

private theorem checkBothAtomicVC_sound
    {R r b c h sRem dB dC mB mC both uB vB uC vC W WB WC WB1 : ℕ}
    (hV : 149 ≤ 3 * W)
    (hW : R * W ≤ (b - 2) * (uB * vB) + (c - 2) * (uC * vC) + 2 * (R * R) + R * (b + c))
    (hWB : R * WB + 2 * (uB * vB) ≤ (c - h - 2) * (uC * vC) + 2 * (R * R) + (c - h) * R)
    (hWC : R * WC + 2 * (uC * vC) ≤ (b - h - 2) * (uB * vB) + 2 * (R * R) + (b - h) * R)
    (hWB1 : WB1 ≤ WB)
    (hWC1 : mC + (13 - dC - both) * (projQ r uC + projQ r vC) +
      both * max (projQ r uC + projQ r vC) (b - 1 - h) ≤ WC)
    (hdisjD : (sRem + 3 ≤ dB ∨ sRem + 3 ≤ dC) → mB + mC + 3 * both ≤ W)
    (hchk : checkBothAtomicVC R r b c h sRem dB dC mB mC both uC (uB * vB) WB1 vC = true) :
    False := by
  unfold checkBothAtomicVC at hchk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have h1 := Nat.mul_le_mul_left R hWB1
  have h2 := Nat.mul_le_mul_left R hWC1
  have h3 := Nat.mul_le_mul_left R hV
  rcases hchk with ((hgt | hgt) | hgt) | ⟨hd, hgt⟩
  · omega
  · omega
  · nlinarith only [h3, hW, hgt]
  · have h4 := Nat.mul_le_mul_left R (hdisjD hd); omega

private theorem checkBothAtomicVB_sound
    {R r b c h sRem dB dC mB mC both uB vB uC vC W WB WC vClo vChi vmaxsum PClo WC0 : ℕ}
    (huC : 1 ≤ uC) (hPK : uB * vB + uC * vC ≤ R * R)
    (hvClo : vClo ≤ vC) (hvChi : vC ≤ vChi) (hvsum : vB + vC ≤ vmaxsum)
    (hPClo : PClo ≤ uC * vC) (hWC0 : WC0 ≤ WC)
    (hV : 149 ≤ 3 * W)
    (hW : R * W ≤ (b - 2) * (uB * vB) + (c - 2) * (uC * vC) + 2 * (R * R) + R * (b + c))
    (hWB : R * WB + 2 * (uB * vB) ≤ (c - h - 2) * (uC * vC) + 2 * (R * R) + (c - h) * R)
    (hWC : R * WC + 2 * (uC * vC) ≤ (b - h - 2) * (uB * vB) + 2 * (R * R) + (b - h) * R)
    (hlowB : mB + (13 - dB - both) * (projQ r uB + projQ r vB) +
      both * max (projQ r uB + projQ r vB) (c - 1 - h) ≤ WB)
    (hlowC : mC + (13 - dC - both) * (projQ r uC + projQ r vC) +
      both * max (projQ r uC + projQ r vC) (b - 1 - h) ≤ WC)
    (hdisjD : (sRem + 3 ≤ dB ∨ sRem + 3 ≤ dC) → mB + mC + 3 * both ≤ W)
    (hchk : checkBothAtomicVB R r b c h sRem dB dC mB mC both uB uC (projQ r uB)
      vClo vChi vmaxsum PClo WC0 vB = true) : False := by
  unfold checkBothAtomicVB at hchk
  dsimp only at hchk
  set PB := uB * vB
  set vChi2 := min vChi (min (vmaxsum - vB) ((R * R - PB) / uC))
  have hvC_hi2 : vC ≤ vChi2 := le_min hvChi (le_min (by omega)
    (mul_le_div_iff (by omega) (by omega)))
  rw [ite_eq_right (show ¬ (vChi2 < vClo) by omega)] at hchk
  set WB1 := mB + (13 - dB - both) * (projQ r uB + projQ r vB) +
    both * max (projQ r uB + projQ r vB) (c - 1 - h)
  set PChi2 := uC * vChi2
  have hPC_hi2 : uC * vC ≤ PChi2 := Nat.mul_le_mul_left uC hvC_hi2
  have hnot_WB1 : ¬ (R * WB1 + 2 * PB > (c - h - 2) * PChi2 + 2 * (R * R) + (c - h) * R) :=
    Nat.not_lt.2 (by
      have h1 := Nat.mul_le_mul_left R hlowB
      have h2 := Nat.mul_le_mul_left (c - h - 2) hPC_hi2; omega)
  have hnot_WC1 : ¬ (R * WC0 + 2 * PClo > (b - h - 2) * PB + 2 * (R * R) + (b - h) * R) :=
    Nat.not_lt.2 (by have h1 := Nat.mul_le_mul_left R hWC0; omega)
  have hnot_V1 : ¬ (R * 149 > 3 * ((b - 2) * PB + (c - 2) * PChi2 + 2 * (R * R) + R * (b + c))) :=
    Nat.not_lt.2 (by
      have h1 := Nat.mul_le_mul_left R hV
      have h2 := Nat.mul_le_mul_left (c - 2) hPC_hi2
      nlinarith only [h1, hW, h2])
  have hnot_D1 : ¬ ((decide (dB ≥ sRem + 3) || decide (dC ≥ sRem + 3)) &&
      decide (R * (mB + mC + 3 * both) >
        (b - 2) * PB + (c - 2) * PChi2 + 2 * (R * R) + R * (b + c))) = true := by
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    rintro ⟨hd, hgt⟩
    have h1 := Nat.mul_le_mul_left R (hdisjD hd)
    have h2 := Nat.mul_le_mul_left (c - 2) hPC_hi2; omega
  rw [ite_eq_right hnot_WB1, ite_eq_right hnot_WC1, ite_eq_right hnot_V1,
    ite_eq_right hnot_D1] at hchk
  exact checkBothAtomicVC_sound hV hW hWB hWC hlowB hlowC hdisjD
    (allRange_spec hchk (x := vC) hvClo (by omega))

private theorem checkBothAtomicUV_sound
    {R r b c h sRem powRem dB dC mB mC sB sC lB lC both uB vB uC vC W WB WC : ℕ}
    (hb2 : 2 ≤ b) (hbc : b ≤ c) (huB : 1 ≤ uB) (huC : 1 ≤ uC)
    (hvBR : vB ≤ R) (hvCR : vC ≤ R) (hX : uB + uC ≤ R) (hPK : uB * vB + uC * vC ≤ R * R)
    (hsB : sB ≤ uB + vB) (hlBu : lB ≤ uB) (hlBv : lB ≤ vB)
    (hsC : sC ≤ uC + vC) (hlCu : lC ≤ uC) (hlCv : lC ≤ vC)
    (hshB : uB * (vB + vC - R) ≤ powRem) (hshC : uC * (vC + vB - R) ≤ powRem)
    (hV : 149 ≤ 3 * W)
    (hW : R * W ≤ (b - 2) * (uB * vB) + (c - 2) * (uC * vC) + 2 * (R * R) + R * (b + c))
    (hWB : R * WB + 2 * (uB * vB) ≤ (c - h - 2) * (uC * vC) + 2 * (R * R) + (c - h) * R)
    (hWC : R * WC + 2 * (uC * vC) ≤ (b - h - 2) * (uB * vB) + 2 * (R * R) + (b - h) * R)
    (hlowB : mB + (13 - dB - both) * (projQ r uB + projQ r vB) +
      both * max (projQ r uB + projQ r vB) (c - 1 - h) ≤ WB)
    (hlowC : mC + (13 - dC - both) * (projQ r uC + projQ r vC) +
      both * max (projQ r uC + projQ r vC) (b - 1 - h) ≤ WC)
    (hdisjD : (sRem + 3 ≤ dB ∨ sRem + 3 ≤ dC) → mB + mC + 3 * both ≤ W)
    (hchk : checkBothAtomicUV R r b c h sRem powRem dB dC mB mC sB sC lB lC both = true) :
    False := by
  unfold checkBothAtomicUV at hchk
  dsimp only at hchk
  have hstepU := allRange_spec hchk (x := uB) hlBu (by omega)
  clear hchk
  set vBlo := max lB (sB - uB)
  have hvBlo_le : vBlo ≤ vB := max_le hlBv (by omega)
  rw [ite_eq_right (show ¬ (vBlo > R) by omega)] at hstepU
  have hstepUC := allRange_spec hstepU (x := uC) hlCu (by omega)
  clear hstepU
  set vClo := max lC (sC - uC)
  have hvClo_le : vClo ≤ vC := max_le hlCv (by omega)
  rw [ite_eq_right (show ¬ (vClo > R) by omega)] at hstepUC
  set PBlo := uB * vBlo
  set PClo := uC * vClo
  have hPBlo_le : PBlo ≤ uB * vB := Nat.mul_le_mul_left uB hvBlo_le
  have hPClo_le : PClo ≤ uC * vC := Nat.mul_le_mul_left uC hvClo_le
  rw [ite_eq_right (show ¬ (PBlo + PClo > R * R) by omega)] at hstepUC
  set vmaxsum := R + powRem / max uB uC
  have hvsum_le : vB + vC ≤ vmaxsum := by
    have hmul : max uB uC * (vB + vC - R) ≤ powRem := by
      rcases le_total uB uC with hle | hle
      · rw [max_eq_right hle]; simpa [add_comm vC vB] using hshC
      · rw [max_eq_left hle]; exact hshB
    have hdiv : vB + vC - R ≤ powRem / max uB uC := mul_le_div_iff (by omega) hmul
    omega
  rw [ite_eq_right (show ¬ (vBlo + vClo > vmaxsum) by omega)] at hstepUC
  set vBhi := min R (min (vmaxsum - vClo) ((R * R - PClo) / uB))
  set vChi := min R (min (vmaxsum - vBlo) ((R * R - PBlo) / uC))
  have hvB_hi : vB ≤ vBhi := le_min hvBR (le_min (by omega) (mul_le_div_iff (by omega) (by omega)))
  have hvC_hi : vC ≤ vChi := le_min hvCR (le_min (by omega) (mul_le_div_iff (by omega) (by omega)))
  have hnot_vhi : ¬ (decide (vBhi < vBlo) || decide (vChi < vClo)) = true := by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega
  rw [ite_eq_right hnot_vhi] at hstepUC
  set PBhi := uB * vBhi
  set PChi := uC * vChi
  have hPB_hi : uB * vB ≤ PBhi := Nat.mul_le_mul_left uB hvB_hi
  have hPC_hi : uC * vC ≤ PChi := Nat.mul_le_mul_left uC hvC_hi
  set qB0 := projQ r uB + projQ r vBlo
  set qC0 := projQ r uC + projQ r vClo
  have hqB0_le : qB0 ≤ projQ r uB + projQ r vB := Nat.add_le_add_left (projQ_mono hvBlo_le) _
  have hqC0_le : qC0 ≤ projQ r uC + projQ r vC := Nat.add_le_add_left (projQ_mono hvClo_le) _
  set WB0 := mB + (13 - dB - both) * qB0 + both * max qB0 (c - 1 - h)
  set WC0 := mC + (13 - dC - both) * qC0 + both * max qC0 (b - 1 - h)
  have hWB0_le : WB0 ≤ WB := by
    have h1 := Nat.mul_le_mul_left (13 - dB - both) hqB0_le
    have h2 := Nat.mul_le_mul_left both (max_le_max_right (c - 1 - h) hqB0_le); omega
  have hWC0_le : WC0 ≤ WC := by
    have h1 := Nat.mul_le_mul_left (13 - dC - both) hqC0_le
    have h2 := Nat.mul_le_mul_left both (max_le_max_right (b - 1 - h) hqC0_le); omega
  set sumMax := min (R * R) (PBhi + PChi)
  set linMax := (b - 2) * sumMax + (c - b) * PChi
  have hlin_le : (b - 2) * (uB * vB) + (c - 2) * (uC * vC) ≤ linMax := by
    have hsum : uB * vB + uC * vC ≤ sumMax := le_min hPK (by omega)
    have h1 : (b - 2) * (uB * vB) + (c - 2) * (uC * vC) =
        (b - 2) * (uB * vB + uC * vC) + (c - b) * (uC * vC) := by
      have hcb : (b - 2) + (c - b) = c - 2 := by omega
      rw [mul_add, add_assoc, ← Nat.add_mul, hcb]
    have h2 := Nat.mul_le_mul_left (b - 2) hsum
    have h3 := Nat.mul_le_mul_left (c - b) hPC_hi; omega
  have hnot_WB0 : ¬ (R * WB0 + 2 * PBlo > (c - h - 2) * PChi + 2 * (R * R) + (c - h) * R) :=
    Nat.not_lt.2 (by
      have h1 := Nat.mul_le_mul_left R hWB0_le
      have h2 := Nat.mul_le_mul_left (c - h - 2) hPC_hi; omega)
  have hnot_WC0 : ¬ (R * WC0 + 2 * PClo > (b - h - 2) * PBhi + 2 * (R * R) + (b - h) * R) :=
    Nat.not_lt.2 (by
      have h1 := Nat.mul_le_mul_left R hWC0_le
      have h2 := Nat.mul_le_mul_left (b - h - 2) hPB_hi; omega)
  have hnot_V0 : ¬ (R * 149 > 3 * (linMax + 2 * (R * R) + R * (b + c))) := Nat.not_lt.2 (by
    have h1 := Nat.mul_le_mul_left R hV; nlinarith only [h1, hW, hlin_le])
  have hnot_D0 : ¬ ((decide (dB ≥ sRem + 3) || decide (dC ≥ sRem + 3)) &&
      decide (R * (mB + mC + 3 * both) > linMax + 2 * (R * R) + R * (b + c))) = true := by
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    rintro ⟨hd, hgt⟩
    have h1 := Nat.mul_le_mul_left R (hdisjD hd); omega
  rw [ite_eq_right hnot_WB0, ite_eq_right hnot_WC0, ite_eq_right hnot_V0,
    ite_eq_right hnot_D0] at hstepUC
  exact checkBothAtomicVB_sound huC hPK hvClo_le hvC_hi hvsum_le hPClo_le hWC0_le hV hW hWB hWC
    hlowB hlowC hdisjD (allRange_spec hstepUC (x := vB) hvBlo_le (by omega))

theorem both_atomic_twelve_absurd {k b c h uB vB uC vC dB dC W WB WC : ℕ}
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hb3 : 3 ≤ b) (hc4 : 4 ≤ c) (hbc : b ≤ c) (hh1 : h ≤ 1)
    (hsum_bc : b + c ≤ 10 + h) (huB : 1 ≤ uB) (hvB : 1 ≤ vB) (huC : 1 ≤ uC) (hvC : 1 ≤ vC)
    (huBR : uB ≤ 10 + k) (hvBR : vB ≤ 10 + k) (huCR : uC ≤ 10 + k) (hvCR : vC ≤ 10 + k)
    (hX : uB + uC ≤ 10 + k) (hPK : uB * vB + uC * vC ≤ (10 + k) * (10 + k))
    (hdB_ub : dB + b + 1 ≤ 12) (hdC_ub : dC + c + 1 ≤ 12)
    (hV : 149 ≤ 3 * W)
    (hW : (10 + k) * W + 2 * (uB * vB + uC * vC) ≤
      b * (uB * vB) + c * (uC * vC) + (10 + k) * (10 + k) * 2 + (10 + k) * (b + c))
    (hWB : (10 + k) * WB + 2 * (uB * vB + uC * vC) ≤
      (c - h) * (uC * vC) + (10 + k) * (10 + k) * 2 + (10 + k) * (c - h))
    (hWC : (10 + k) * WC + 2 * (uB * vB + uC * vC) ≤
      (b - h) * (uB * vB) + (10 + k) * (10 + k) * 2 + (10 + k) * (b - h))
    (h3B : (b - 1) * ((11 + k) - uB + ((11 + k) - vB) + (13 - dB)) ≤ b * (13 + k) + 1)
    (h3C : (c - 1) * ((11 + k) - uC + ((11 + k) - vC) + (13 - dC)) ≤ c * (13 + k) + 1)
    (h2Bu : (b - 1) * ((11 + k) - uB + (13 - dB)) ≤ b * (11 + k))
    (h2Bv : (b - 1) * ((11 + k) - vB + (13 - dB)) ≤ b * (11 + k))
    (h2Cu : (c - 1) * ((11 + k) - uC + (13 - dC)) ≤ c * (11 + k))
    (h2Cv : (c - 1) * ((11 + k) - vC + (13 - dC)) ≤ c * (11 + k))
    (hlowB : let both := 13 - dB - dC
      let qB := projQ (11 + k) uB + projQ (11 + k) vB
      max ((dB - 1) ^ 2) (3 * dB) + (13 - dB - both) * qB + both * max qB (c - 1 - h) ≤ WB)
    (hlowC : let both := 13 - dB - dC
      let qC := projQ (11 + k) uC + projQ (11 + k) vC
      max ((dC - 1) ^ 2) (3 * dC) + (13 - dC - both) * qC + both * max qC (b - 1 - h) ≤ WC)
    (hshB : uB * (vB + vC - (10 + k)) ≤ 2 ^ (10 + h - b - c))
    (hshC : uC * (vC + vB - (10 + k)) ≤ 2 ^ (10 + h - b - c))
    (hdisjD : (10 + h - b - c + 3 ≤ dB ∨ 10 + h - b - c + 3 ≤ dC) →
      max ((dB - 1) ^ 2) (3 * dB) + max ((dC - 1) ^ 2) (3 * dC) + 3 * (13 - dB - dC) ≤ W) :
    False := by
  have hb5 : b ≤ 5 := by omega
  have hcell : checkBothAtomicCell k b c h = true := by
    have hboth : (checkBothAtomicCell k b c 0 && checkBothAtomicCell k b c 1) = true := by
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
      · have h1 := allRange_spec cert_both_atomic_3 (x := b) hb3 (by omega)
        exact allRange_spec h1 (x := c) (by omega) (by omega)
      · rcases (show b = 3 ∨ b = 4 ∨ b = 5 by omega) with rfl | rfl | rfl
        · exact allRange_spec cert_both_atomic_4_b3 (x := c) hc4 (by omega)
        · exact allRange_spec cert_both_atomic_4_b4 (x := c) hc4 (by omega)
        · exact allRange_spec cert_both_atomic_4_b5 (x := c) (by omega) (by omega)
    rw [Bool.and_eq_true] at hboth
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
    · exact hboth.1
    · exact hboth.2
  unfold checkBothAtomicCell at hcell
  rw [ite_eq_right (show ¬ (b + c > 10 + h) by omega)] at hcell
  dsimp only at hcell
  set R := 10 + k
  set r := 11 + k
  set rB := r / (b - 1)
  set rC := r / (c - 1)
  set SB0 := 2 * r + 13 - (b * (r + 2) + 1) / (b - 1)
  set SC0 := 2 * r + 13 - (c * (r + 2) + 1) / (c - 1)
  set dsum := max (SB0 + SC0 - 3 * R) (26 - R - rB - rC)
  have hSB : SB0 - dB ≤ uB + vB := Witness.three_cell_le
    (by simpa [r, show 13 + k = r + 2 by omega] using h3B) (by omega) (by omega) (by omega)
    (by omega)
  have hSC : SC0 - dC ≤ uC + vC := Witness.three_cell_le
    (by simpa [r, show 13 + k = r + 2 by omega] using h3C) (by omega) (by omega) (by omega)
    (by omega)
  have hlBu0 : 13 - dB - rB ≤ uB := Witness.two_cell_le h2Bu (by omega) (by omega) (by omega)
  have hlBv0 : 13 - dB - rB ≤ vB := Witness.two_cell_le h2Bv (by omega) (by omega) (by omega)
  have hlCu0 : 13 - dC - rC ≤ uC := Witness.two_cell_le h2Cu (by omega) (by omega) (by omega)
  have hlCv0 : 13 - dC - rC ≤ vC := Witness.two_cell_le h2Cv (by omega) (by omega) (by omega)
  have hdsum_le : dsum ≤ dB + dC := max_le (by omega) (by omega)
  have hch2 : c - h = (c - h - 2) + 2 := by omega
  have hbh2 : b - h = (b - h - 2) + 2 := by omega
  have hWB_simp : R * WB + 2 * (uB * vB) ≤ (c - h - 2) * (uC * vC) + 2 * (R * R) + (c - h) * R := by
    have hmul : (c - h) * (uC * vC) = (c - h - 2) * (uC * vC) + 2 * (uC * vC) := by
      rw [← Nat.add_mul, ← hch2]
    nlinarith only [hWB, hmul]
  have hWC_simp : R * WC + 2 * (uC * vC) ≤ (b - h - 2) * (uB * vB) + 2 * (R * R) + (b - h) * R := by
    have hmul : (b - h) * (uB * vB) = (b - h - 2) * (uB * vB) + 2 * (uB * vB) := by
      rw [← Nat.add_mul, ← hbh2]
    nlinarith only [hWC, hmul]
  have hW_simp : R * W ≤ (b - 2) * (uB * vB) + (c - 2) * (uC * vC) + 2 * (R * R) + R * (b + c) := by
    have hb2 : b * (uB * vB) = (b - 2) * (uB * vB) + 2 * (uB * vB) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hc2 : c * (uC * vC) = (c - 2) * (uC * vC) + 2 * (uC * vC) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    nlinarith only [hW, hb2, hc2]
  have hsqB_eq : (dB - 1) ^ 2 = (dB - 1) * (dB - 1) := sq _
  have hsqC_eq : (dC - 1) ^ 2 = (dC - 1) * (dC - 1) := sq _
  dsimp only at hlowB hlowC
  rw [hsqB_eq] at hlowB; rw [hsqC_eq] at hlowC
  set mB := max ((dB - 1) * (dB - 1)) (3 * dB)
  set mC := max ((dC - 1) * (dC - 1)) (3 * dC)
  have hmB_le : mB ≤ WB := by omega
  have hmC_le : mC ≤ WC := by omega
  have hWB_top : WB ≤ (c - h) * (R + 1) := by
    refine Nat.le_of_mul_le_mul_left (c := R) ?_ (by omega)
    have hpc : uC * vC ≤ R * R := Nat.mul_le_mul huCR hvCR
    have hm1 := Nat.mul_le_mul_left (c - h - 2) hpc
    have hm2 : (c - h - 2) * (R * R) + 2 * (R * R) = (c - h) * (R * R) := by
      rw [← Nat.add_mul, ← hch2]
    nlinarith only [hWB_simp, hm1, hm2]
  have hWC_top : WC ≤ (b - h) * (R + 1) := by
    refine Nat.le_of_mul_le_mul_left (c := R) ?_ (by omega)
    have hpb : uB * vB ≤ R * R := Nat.mul_le_mul huBR hvBR
    have hm1 := Nat.mul_le_mul_left (b - h - 2) hpb
    have hm2 : (b - h - 2) * (R * R) + 2 * (R * R) = (b - h) * (R * R) := by
      rw [← Nat.add_mul, ← hbh2]
    nlinarith only [hWC_simp, hm1, hm2]
  have hstepB := allRange_spec hcell (x := dB) (Nat.zero_le dB) (by omega)
  clear hcell
  rw [ite_eq_right (show ¬ (mB > (c - h) * (R + 1)) by omega)] at hstepB
  set sB := max 2 (SB0 - dB)
  set lB := max 1 (max (13 - dB - rB) (sB - R))
  have hsB_le : sB ≤ uB + vB := max_le (by omega) hSB
  have hlB_u : lB ≤ uB := max_le huB (max_le hlBu0 (by omega))
  have hlB_v : lB ≤ vB := max_le hvB (max_le hlBv0 (by omega))
  have hstepC := allRange_spec hstepB (x := dC) (by omega) (by omega)
  clear hstepB
  rw [ite_eq_right (show ¬ (mC > (b - h) * (R + 1)) by omega)] at hstepC
  set sC := max 2 (SC0 - dC)
  set lC := max 1 (max (13 - dC - rC) (sC - R))
  have hsC_le : sC ≤ uC + vC := max_le (by omega) hSC
  have hlC_u : lC ≤ uC := max_le huC (max_le hlCu0 (by omega))
  have hlC_v : lC ≤ vC := max_le hvC (max_le hlCv0 (by omega))
  have hnot_l : ¬ (decide (lB + lC > R) || decide (sB + sC > 3 * R)) = true := by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega
  rw [ite_eq_right hnot_l] at hstepC
  exact checkBothAtomicUV_sound (by omega) hbc huB huC hvBR hvCR hX hPK hsB_le hlB_u hlB_v
    hsC_le hlC_u hlC_v hshB hshC hV hW_simp hWB_simp hWC_simp hlowB hlowC
    (fun hd => by have := hdisjD hd; rw [hsqB_eq, hsqC_eq] at this; exact this) hstepC

end TwelveCert

end FranklHeightSix
