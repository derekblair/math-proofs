import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathProofs.FranklHeightSixRestrictions.HighMassCoplanar
import MathProofs.FranklHeightSixRestrictions.ProjectedGeometry

/-!
# Kernel-verified projected certificates and the unconditional `n < 23,000` cutoff

Formalizes the projected quartic and cubic cell certificates (`frankl-23000-cutoff.md` &
`frankl-23000-projection.py`) using a pure positive-denominator rational arithmetic kernel
(`PFrac`, avoiding `Nat.gcd` so pure kernel `decide` uses only GMP integer primitives and zero
`native_decide`) on an adaptive 11-cell partition across the three mass regimes:

- Low regime (`t ≤ 12 n`, `K = 0.02607`, `S ≥ 24457/25000`): 2 quartic cells + 1 cubic cell + tiny cubic.
- Middle regime (`12 n ≤ t ≤ 15.9 n`, `K = 0.02925`, `S ≥ 24371/25000`): 3 quartic cells + 1 cubic cell + tiny cubic.
- High regime (`15.9 n ≤ t ≤ 19 n`, `K = 0.02952`, `S ≥ 970501/1000000`): 6 quartic cells + 1 cubic cell + tiny cubic.

Combining these three regime eliminations with `HighMassCoplanar.isMinimum_high_mass_bound`
(`t ≤ 19 n`) and `AmbientThirdIntersection.isMinimum_exists_long_line_{low,middle,high}` yields the
unconditional headline cutoff **`isMinimum_ground_lt_23000`**: every `FranklHeightSix.IsMinimum 6 F`
over `ℕ` has `(FranklHeightSix.ground F).card < 23000`.
-/

namespace FranklHeightSixRestrictions

open Finset

namespace ProjectedCertificates

/-! ## 1. GCD-free positive-denominator rational arithmetic (`PFrac`) for pure kernel `decide` -/

/-- Unnormalized rational `num / den` with `0 < den`, avoiding `Nat.gcd` so pure kernel `decide`
reduces directly via GMP integer primitives in both `lean` and `leanchecker --fresh`. -/
structure PFrac where
  num : ℤ
  den : ℕ
  den_pos : 0 < den

namespace PFrac

/-- Real value `num / den` of a `PFrac`. -/
noncomputable def toReal (a : PFrac) : ℝ := (a.num : ℝ) / (a.den : ℝ)

def ofNat (n : ℕ) : PFrac := ⟨(n : ℤ), 1, Nat.one_pos⟩

def mkNat (n d : ℕ) (hd : 0 < d) : PFrac := ⟨(n : ℤ), d, hd⟩

def add (a b : PFrac) : PFrac :=
  ⟨a.num * (b.den : ℤ) + b.num * (a.den : ℤ), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : PFrac) : PFrac :=
  ⟨a.num * (b.den : ℤ) - b.num * (a.den : ℤ), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : PFrac) : PFrac :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def pow (a : PFrac) (k : ℕ) : PFrac :=
  ⟨a.num ^ k, a.den ^ k, Nat.pow_pos a.den_pos⟩

def divNat (a : PFrac) (d : ℕ) (hd : 0 < d) : PFrac :=
  ⟨a.num, a.den * d, Nat.mul_pos a.den_pos hd⟩

def divPos (a b : PFrac) (hb : 0 < b.num) : PFrac :=
  ⟨a.num * (b.den : ℤ), a.den * b.num.toNat, Nat.mul_pos a.den_pos (by omega)⟩

def ltBool (a b : PFrac) : Bool :=
  decide (a.num * (b.den : ℤ) < b.num * (a.den : ℤ))

def leBool (a b : PFrac) : Bool :=
  decide (a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ))

theorem den_pos_real (a : PFrac) : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast a.den_pos

theorem toReal_ofNat (n : ℕ) : (ofNat n).toReal = (n : ℝ) := by
  simp [toReal, ofNat]

theorem toReal_mkNat (n d : ℕ) (hd : 0 < d) : (mkNat n d hd).toReal = (n : ℝ) / (d : ℝ) := by
  simp [toReal, mkNat]

theorem toReal_add (a b : PFrac) : (add a b).toReal = a.toReal + b.toReal := by
  have ha : (a.den : ℝ) ≠ 0 := ne_of_gt a.den_pos_real
  have hb : (b.den : ℝ) ≠ 0 := ne_of_gt b.den_pos_real
  simp only [toReal, add]
  push_cast
  field_simp [ha, hb]

theorem toReal_sub (a b : PFrac) : (sub a b).toReal = a.toReal - b.toReal := by
  have ha : (a.den : ℝ) ≠ 0 := ne_of_gt a.den_pos_real
  have hb : (b.den : ℝ) ≠ 0 := ne_of_gt b.den_pos_real
  simp only [toReal, sub]
  push_cast
  field_simp [ha, hb]

theorem toReal_mul (a b : PFrac) : (mul a b).toReal = a.toReal * b.toReal := by
  simp only [toReal, mul]
  push_cast
  ring

theorem toReal_pow (a : PFrac) (k : ℕ) : (pow a k).toReal = a.toReal ^ k := by
  simp only [toReal, pow, div_pow]
  push_cast
  rfl

theorem toReal_divNat (a : PFrac) (d : ℕ) (hd : 0 < d) :
    (divNat a d hd).toReal = a.toReal / (d : ℝ) := by
  simp only [toReal, divNat, Nat.cast_mul, div_div]

theorem toReal_divPos (a b : PFrac) (hb : 0 < b.num) :
    (divPos a b hb).toReal = a.toReal / b.toReal := by
  have ha : (a.den : ℝ) ≠ 0 := ne_of_gt a.den_pos_real
  have hb_den : (b.den : ℝ) ≠ 0 := ne_of_gt b.den_pos_real
  have hbn_eq : ((b.num.toNat : ℕ) : ℝ) = (b.num : ℝ) := by
    have h1 : (b.num.toNat : ℤ) = b.num := Int.toNat_of_nonneg (le_of_lt hb)
    exact_mod_cast h1
  have hbn_ne : (b.num : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hb : (0 : ℝ) < (b.num : ℝ))
  simp only [toReal, divPos]
  push_cast
  rw [hbn_eq]
  field_simp [ha, hb_den, hbn_ne]

theorem toReal_pos_of_num_pos {a : PFrac} (h : 0 < a.num) : 0 < a.toReal :=
  div_pos (by exact_mod_cast h) a.den_pos_real

theorem toReal_lt_of_ltBool {a b : PFrac} (h : ltBool a b = true) : a.toReal < b.toReal := by
  have hi : a.num * (b.den : ℤ) < b.num * (a.den : ℤ) := of_decide_eq_true h
  have hr : (a.num : ℝ) * (b.den : ℝ) < (b.num : ℝ) * (a.den : ℝ) := by exact_mod_cast hi
  simp only [toReal]
  rwa [div_lt_div_iff₀ a.den_pos_real b.den_pos_real]

theorem toReal_le_of_leBool {a b : PFrac} (h : leBool a b = true) : a.toReal ≤ b.toReal := by
  have hi : a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ) := of_decide_eq_true h
  have hr : (a.num : ℝ) * (b.den : ℝ) ≤ (b.num : ℝ) * (a.den : ℝ) := by exact_mod_cast hi
  simp only [toReal]
  rwa [div_le_div_iff₀ a.den_pos_real b.den_pos_real]

end PFrac

/-- Fast `O(1)` computation of `C(k, 2)` for kernel `decide`. -/
def chooseTwo (k : ℕ) : ℕ := k * (k - 1) / 2

theorem chooseTwo_eq (k : ℕ) : chooseTwo k = k.choose 2 := by
  have h := two_mul_choose_two k
  dsimp only [chooseTwo]
  omega

/-! ## 2. Certified quartic cell verifier and soundness -/

/-- One adaptive quartic block-density cell `[l, u]` with overlap parameter `j`, absolute line cap
`cap`, and scaled line cap `J` (`ℓ ≤ (J / N) n`). -/
structure QuarticCell where
  l : PFrac
  u : PFrac
  j : ℕ
  hj : 2 ≤ j
  cap : ℕ
  J : ℕ
  hJ : 1 ≤ J

/-- Overlap upper bound `H(u) = j * T / (j - 1) + j * u / 2` in `PFrac`. -/
def cellH (T : PFrac) (c : QuarticCell) : PFrac :=
  PFrac.add
    (PFrac.divNat (PFrac.mul (PFrac.ofNat c.j) T) (c.j - 1) (by have := c.hj; omega))
    (PFrac.divNat (PFrac.mul (PFrac.ofNat c.j) c.u) 2 (by decide))

theorem cellH_toReal (T : PFrac) (c : QuarticCell) :
    (cellH T c).toReal =
      (c.j : ℝ) * T.toReal / ((c.j : ℝ) - 1) + (c.j : ℝ) * c.u.toReal / 2 := by
  have hcast : ((c.j - 1 : ℕ) : ℝ) = (c.j : ℝ) - 1 := by
    have hj1 : 1 ≤ c.j := by have := c.hj; omega
    simpa using (Nat.cast_sub hj1 : ((c.j - 1 : ℕ) : ℝ) = (c.j : ℝ) - (1 : ℕ))
  simp only [cellH, PFrac.toReal_add, PFrac.toReal_divNat, PFrac.toReal_mul, PFrac.toReal_ofNat,
    hcast, Nat.cast_ofNat]

/-- Long-line penalty term for one `(cell, q_cnt)` quartic check (no `Nat.gcd`). -/
def cellLong (N : ℕ) (hN : 0 < N) (ql : ℕ) (c : QuarticCell) (y hp : PFrac)
    (hy : 0 < y.num) : PFrac :=
  if c.cap < 40 then PFrac.ofNat 0 else
    let y4N3 := PFrac.mul (PFrac.pow y 4) (PFrac.pow (PFrac.ofNat N) 3)
    have hy4N3 : 0 < y4N3.num := by
      dsimp only [y4N3, PFrac.mul, PFrac.pow, PFrac.ofNat]
      exact Int.mul_pos (pow_pos hy 4) (pow_pos (by omega : (0 : ℤ) < (N : ℤ)) 3)
    PFrac.divPos
      (PFrac.mul (PFrac.add hp (PFrac.divNat (PFrac.ofNat (chooseTwo (ql - 1))) N hN))
        (PFrac.pow (PFrac.ofNat (min c.cap 299)) 4))
      y4N3 hy4N3

private theorem cellLong_toReal {N : ℕ} (hN : 0 < N) (ql : ℕ) (c : QuarticCell)
    (y hp : PFrac) (hy : 0 < y.num) :
    (cellLong N hN ql c y hp hy).toReal =
      if c.cap < 40 then 0 else
        (hp.toReal + ((ql - 1).choose 2 : ℝ) / (N : ℝ)) *
          ((min c.cap 299 : ℕ) : ℝ) ^ 4 / (y.toReal ^ 4 * (N : ℝ) ^ 3) := by
  unfold cellLong
  split_ifs with h40
  · simp [PFrac.toReal_ofNat]
  · simp only [PFrac.toReal_divPos, PFrac.toReal_mul, PFrac.toReal_add, PFrac.toReal_divNat,
      PFrac.toReal_pow, PFrac.toReal_ofNat, chooseTwo_eq]

/-- Pure `Bool` checker for one `(cell, q_cnt)` quartic verification step (no `Nat.gcd`). -/
def checkQuarticQ (N : ℕ) (hN : 0 < N) (T S : PFrac) (ql : ℕ) (c : QuarticCell) (q_cnt : ℕ) : Bool :=
  let H := cellH T c
  let y := PFrac.sub c.l (PFrac.divNat (PFrac.ofNat (q_cnt * c.J)) N hN)
  let hp := PFrac.add
    (PFrac.sub H (PFrac.mul (PFrac.ofNat q_cnt)
      (PFrac.sub S (PFrac.divNat (PFrac.sub H S) 299 (by decide)))))
    (PFrac.divNat (PFrac.ofNat (chooseTwo q_cnt)) N hN)
  let Sq := PFrac.sub S (PFrac.divNat (PFrac.ofNat q_cnt) N hN)
  if hy : 0 < y.num then
    if PFrac.ltBool hp Sq then
      true
    else if hhp : 0 < hp.num then
      let yN := PFrac.mul y (PFrac.ofNat N)
      have hyN : 0 < yN.num := by
        dsimp only [yN, PFrac.mul, PFrac.ofNat]
        exact Int.mul_pos hy (by omega)
      let z := PFrac.sub Sq (PFrac.divPos (PFrac.mul (PFrac.ofNat 3) hp) yN hyN)
      if hz : 0 < z.num then
        let a := min 39 c.cap
        let y2N := PFrac.mul (PFrac.mul y y) (PFrac.ofNat N)
        have hy2N : 0 < y2N.num := by
          dsimp only [y2N, PFrac.mul, PFrac.ofNat]
          exact Int.mul_pos (Int.mul_pos hy hy) (by omega)
        let small := PFrac.divPos (PFrac.mul (PFrac.ofNat ((a - 2) * (a - 3))) c.u) y2N hy2N
        let long := cellLong N hN ql c y hp hy
        let hp3 := PFrac.pow hp 3
        have hhp3 : 0 < hp3.num := by
          dsimp only [hp3, PFrac.pow]; exact pow_pos hhp 3
        let lhs := PFrac.add (PFrac.add (PFrac.ofNat 1) small) long
        let rhs := PFrac.divPos (PFrac.mul (PFrac.ofNat N) (PFrac.pow z 4)) hp3 hhp3
        PFrac.ltBool lhs rhs
      else false
    else false
  else false

/-- Pure `Bool` checker for one `QuarticCell`. -/
def checkQuarticCell (N : ℕ) (hN : 0 < N) (T S : PFrac) (qh ql : ℕ) (c : QuarticCell) : Bool :=
  let H := cellH T c
  let gap := PFrac.sub S c.u
  let HL := PFrac.sub H c.l
  PFrac.ltBool c.u S &&
  PFrac.leBool S H &&
  PFrac.ltBool HL (PFrac.mul (PFrac.ofNat (c.cap + 1)) gap) &&
  PFrac.leBool HL (PFrac.add (PFrac.mul (PFrac.ofNat c.J) gap)
    (PFrac.divNat (PFrac.pow (PFrac.ofNat (c.J - 1)) 2) N hN)) &&
  (List.range (if c.cap < 300 then 1 else qh)).all (checkQuarticQ N hN T S ql c)

private theorem checkQuarticQ_sound {N : ℕ} (hN : 0 < N) {T S : PFrac} {ql : ℕ}
    {c : QuarticCell} {q_cnt : ℕ}
    (hok : checkQuarticQ N hN T S ql c q_cnt = true) :
    let H_val : ℝ := (cellH T c).toReal
    let y : ℝ := c.l.toReal - (q_cnt : ℝ) * (c.J : ℝ) / (N : ℝ)
    let hp : ℝ := H_val - (q_cnt : ℝ) * (S.toReal - (H_val - S.toReal) / 299) + (q_cnt.choose 2 : ℝ) / (N : ℝ)
    0 < y ∧
      (hp < S.toReal - (q_cnt : ℝ) / (N : ℝ) ∨
        (let z : ℝ := S.toReal - (q_cnt : ℝ) / (N : ℝ) - 3 * hp / (y * (N : ℝ))
         let a : ℕ := min 39 c.cap
         let small : ℝ := (((a - 2) * (a - 3) : ℕ) : ℝ) * c.u.toReal / (y * y * (N : ℝ))
         let long : ℝ := if c.cap < 40 then 0 else
           (hp + ((ql - 1).choose 2 : ℝ) / (N : ℝ)) * ((min c.cap 299 : ℕ) : ℝ) ^ 4 / (y ^ 4 * (N : ℝ) ^ 3)
         0 < z ∧ 1 + small + long < (N : ℝ) * z ^ 4 / hp ^ 3)) := by
  dsimp only [checkQuarticQ] at hok ⊢
  set H := cellH T c
  set yF := PFrac.sub c.l (PFrac.divNat (PFrac.ofNat (q_cnt * c.J)) N hN)
  set hpF := PFrac.add
    (PFrac.sub H (PFrac.mul (PFrac.ofNat q_cnt)
      (PFrac.sub S (PFrac.divNat (PFrac.sub H S) 299 (by decide)))))
    (PFrac.divNat (PFrac.ofNat (chooseTwo q_cnt)) N hN)
  set SqF := PFrac.sub S (PFrac.divNat (PFrac.ofNat q_cnt) N hN)
  have hy_eq : yF.toReal = c.l.toReal - (q_cnt : ℝ) * (c.J : ℝ) / (N : ℝ) := by
    simp only [yF, PFrac.toReal_sub, PFrac.toReal_divNat, PFrac.toReal_ofNat, Nat.cast_mul]
  have hhp_eq : hpF.toReal = H.toReal - (q_cnt : ℝ) * (S.toReal - (H.toReal - S.toReal) / 299) +
      (q_cnt.choose 2 : ℝ) / (N : ℝ) := by
    simp only [hpF, PFrac.toReal_add, PFrac.toReal_sub, PFrac.toReal_mul, PFrac.toReal_divNat,
      PFrac.toReal_ofNat, chooseTwo_eq, Nat.cast_ofNat]
  have hSq_eq : SqF.toReal = S.toReal - (q_cnt : ℝ) / (N : ℝ) := by
    simp only [SqF, PFrac.toReal_sub, PFrac.toReal_divNat, PFrac.toReal_ofNat]
  split_ifs at hok with hy hskip hhp hz
  · refine ⟨hy_eq ▸ PFrac.toReal_pos_of_num_pos hy, Or.inl ?_⟩
    rw [← hhp_eq, ← hSq_eq]
    exact PFrac.toReal_lt_of_ltBool hskip
  · refine ⟨hy_eq ▸ PFrac.toReal_pos_of_num_pos hy, Or.inr ?_⟩
    set yN := PFrac.mul yF (PFrac.ofNat N)
    have hyN : 0 < yN.num := by
      dsimp only [yN, PFrac.mul, PFrac.ofNat]; exact Int.mul_pos hy (by omega)
    set zF := PFrac.sub SqF (PFrac.divPos (PFrac.mul (PFrac.ofNat 3) hpF) yN hyN)
    have hz_eq : zF.toReal = S.toReal - (q_cnt : ℝ) / (N : ℝ) -
        3 * hpF.toReal / (yF.toReal * (N : ℝ)) := by
      simp only [zF, yN, PFrac.toReal_sub, PFrac.toReal_divPos, PFrac.toReal_mul, PFrac.toReal_ofNat,
        hSq_eq, Nat.cast_ofNat]
    have hz_pos_r : 0 < S.toReal - (q_cnt : ℝ) / (N : ℝ) -
        3 * hpF.toReal / (yF.toReal * (N : ℝ)) := hz_eq ▸ PFrac.toReal_pos_of_num_pos hz
    have hlt := PFrac.toReal_lt_of_ltBool hok
    simp only [PFrac.toReal_add, PFrac.toReal_divPos, PFrac.toReal_mul, PFrac.toReal_pow,
      PFrac.toReal_ofNat, PFrac.toReal_sub, PFrac.toReal_divNat, cellLong_toReal,
      hz_eq, chooseTwo_eq, hy_eq, hhp_eq, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hlt
    rw [hy_eq, hhp_eq] at hz_pos_r
    exact ⟨hz_pos_r, by simpa only [Nat.cast_mul] using hlt⟩

/-- Soundness of `checkQuarticCell`: if `checkQuarticCell` returns `true`, then no
`RankThreeQuotient D ℬ s` can fall in the block-density interval `[c.l, c.u]`. -/
theorem checkQuarticCell_sound {β : Type*} [DecidableEq β]
    {D : Finset (Finset β)} {ℬ : Finset β} {s N n : ℕ}
    (q : RankThreeQuotient D ℬ s) (hN : 0 < N) (hNn : N ≤ n)
    {T S : PFrac} {qh ql : ℕ} {c : QuarticCell}
    (hok : checkQuarticCell N hN T S qh ql c = true)
    (hb_lo : c.l.toReal * (n : ℝ) ≤ (ℬ.card : ℝ))
    (hb_up : (ℬ.card : ℝ) ≤ c.u.toReal * (n : ℝ))
    (hjb : c.j ≤ ℬ.card)
    (hs_lo : S.toReal * (n : ℝ) ≤ (s : ℝ))
    (hoverlap : ∀ j : ℕ, 2 ≤ j → j ≤ ℬ.card →
      (D.card : ℝ) ≤ (j : ℝ) * T.toReal * (n : ℝ) / ((j : ℝ) - 1) + (j : ℝ) * (ℬ.card : ℝ) / 2)
    (hheavy_lt : (D.filter (fun L => chainRank D L = 2 ∧ 300 ≤ L.card)).card < qh)
    (hlong_lt : (D.filter (fun L => chainRank D L = 2 ∧ 40 ≤ L.card)).card < ql) :
    False := by
  dsimp only [checkQuarticCell] at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨huS, hSH⟩, hcapB⟩, hJB⟩, hallQ⟩ := hok
  have hlu : c.u.toReal < S.toReal := PFrac.toReal_lt_of_ltBool huS
  have hSH_r : S.toReal ≤ (cellH T c).toReal := PFrac.toReal_le_of_leBool hSH
  have hcap_r : (cellH T c).toReal - c.l.toReal < ((c.cap : ℝ) + 1) * (S.toReal - c.u.toReal) := by
    have h := PFrac.toReal_lt_of_ltBool hcapB
    simp only [PFrac.toReal_sub, PFrac.toReal_mul, PFrac.toReal_ofNat, Nat.cast_add, Nat.cast_one] at h
    exact h
  have hJ_r : (cellH T c).toReal - c.l.toReal ≤
      (c.J : ℝ) * (S.toReal - c.u.toReal) + ((c.J : ℝ) - 1) ^ 2 / (N : ℝ) := by
    have h := PFrac.toReal_le_of_leBool hJB
    have hcast : ((c.J - 1 : ℕ) : ℝ) = (c.J : ℝ) - 1 := by
      simpa using (Nat.cast_sub c.hJ : ((c.J - 1 : ℕ) : ℝ) = (c.J : ℝ) - (1 : ℕ))
    simp only [PFrac.toReal_sub, PFrac.toReal_add, PFrac.toReal_mul, PFrac.toReal_divNat,
      PFrac.toReal_pow, PFrac.toReal_ofNat, hcast] at h
    exact h
  have hh_up : (D.card : ℝ) ≤ (cellH T c).toReal * (n : ℝ) := by
    have ho := hoverlap c.j c.hj hjb
    rw [cellH_toReal]
    have hj_nn : (0 : ℝ) ≤ (c.j : ℝ) := by positivity
    have h1 : (c.j : ℝ) * (ℬ.card : ℝ) / 2 ≤ (c.j : ℝ) * (c.u.toReal * (n : ℝ)) / 2 := by
      nlinarith only [hb_up, hj_nn]
    have hrew : ((c.j : ℝ) * T.toReal / ((c.j : ℝ) - 1) + (c.j : ℝ) * c.u.toReal / 2) * (n : ℝ) =
        (c.j : ℝ) * T.toReal * (n : ℝ) / ((c.j : ℝ) - 1) + (c.j : ℝ) * (c.u.toReal * (n : ℝ)) / 2 := by ring
    linarith
  exact ProjectedGeometry.quartic_cell_contradiction q hN hNn hlu hSH_r hb_lo hb_up hs_lo hh_up
    c.hJ hcap_r hJ_r hheavy_lt hlong_lt (fun q_cnt hq => checkQuarticQ_sound hN (hallQ q_cnt hq))

/-- Inductive interval-partition elimination across a list of adjacent `QuarticCell`s. -/
theorem quartic_cells_eliminate {β : Type*} [DecidableEq β]
    {D : Finset (Finset β)} {ℬ : Finset β} {s N n : ℕ}
    (q : RankThreeQuotient D ℬ s) (hN : 0 < N) (hNn : N ≤ n)
    {T S : PFrac} {qh ql : ℕ}
    (hs_lo : S.toReal * (n : ℝ) ≤ (s : ℝ))
    (hoverlap : ∀ j : ℕ, 2 ≤ j → j ≤ ℬ.card →
      (D.card : ℝ) ≤ (j : ℝ) * T.toReal * (n : ℝ) / ((j : ℝ) - 1) + (j : ℝ) * (ℬ.card : ℝ) / 2)
    (hheavy_lt : (D.filter (fun L => chainRank D L = 2 ∧ 300 ≤ L.card)).card < qh)
    (hlong_lt : (D.filter (fun L => chainRank D L = 2 ∧ 40 ≤ L.card)).card < ql)
    (cells : List QuarticCell)
    (hall_ok : cells.all (checkQuarticCell N hN T S qh ql) = true)
    (hall_j : ∀ c ∈ cells, c.j ≤ ℬ.card)
    (hcov : ∃ c ∈ cells, c.l.toReal * (n : ℝ) ≤ (ℬ.card : ℝ) ∧ (ℬ.card : ℝ) ≤ c.u.toReal * (n : ℝ)) :
    False := by
  obtain ⟨c, hc_mem, hb_lo, hb_up⟩ := hcov
  have hok : checkQuarticCell N hN T S qh ql c = true := List.all_eq_true.1 hall_ok c hc_mem
  exact checkQuarticCell_sound q hN hNn hok hb_lo hb_up (hall_j c hc_mem) hs_lo hoverlap hheavy_lt hlong_lt

/-! ## 3. Exact adaptive cell certificates for the three regimes at `N = 23,000` -/

private def N23 : ℕ := 23000
private theorem hN23 : 0 < N23 := by decide

-- Shared endpoints
private def f12 : PFrac := PFrac.mkNat 3 25 (by decide)
private def f_189_250 : PFrac := PFrac.mkNat 189 250 (by decide)
private def f_B_low : PFrac := PFrac.mkNat 97393 100000 (by decide)
private def f_427_1000 : PFrac := PFrac.mkNat 427 1000 (by decide)
private def f_47_50 : PFrac := PFrac.mkNat 47 50 (by decide)
private def f_B_mid : PFrac := PFrac.mkNat 3883 4000 (by decide)
private def f_267_1000 : PFrac := PFrac.mkNat 267 1000 (by decide)
private def f_539_1000 : PFrac := PFrac.mkNat 539 1000 (by decide)
private def f_173_200 : PFrac := PFrac.mkNat 173 200 (by decide)
private def f_23_25 : PFrac := PFrac.mkNat 23 25 (by decide)
private def f_967_1000 : PFrac := PFrac.mkNat 967 1000 (by decide)
private def f_B_high : PFrac := PFrac.mkNat 12131 12500 (by decide)

-- Regime parameters `(T, S_lo)`
private def T_low : PFrac := PFrac.ofNat 12
private def S_low : PFrac := PFrac.mkNat 24457 25000 (by decide)

private def T_mid : PFrac := PFrac.mkNat 159 10 (by decide)
private def S_mid : PFrac := PFrac.mkNat 24371 25000 (by decide)

private def T_high : PFrac := PFrac.ofNat 19
private def S_high : PFrac := PFrac.mkNat 970501 1000000 (by decide)

-- Adaptive quartic cell lists (11 cells total across all 3 regimes, zero cover cases!)
private def lowCells : List QuarticCell := [
  ⟨f12, f_189_250, 7, by decide, 74, 74, by decide⟩,
  ⟨f_189_250, f_B_low, 6, by decide, 3808, 571, by decide⟩
]

private def midCells : List QuarticCell := [
  ⟨f12, f_427_1000, 10, by decide, 35, 36, by decide⟩,
  ⟨f_427_1000, f_47_50, 7, by decide, 614, 408, by decide⟩,
  ⟨f_47_50, f_B_mid, 7, by decide, 5136, 651, by decide⟩
]

private def highCells : List QuarticCell := [
  ⟨f12, f_267_1000, 13, by decide, 31, 32, by decide⟩,
  ⟨f_267_1000, f_539_1000, 9, by decide, 54, 55, by decide⟩,
  ⟨f_539_1000, f_173_200, 8, by decide, 233, 215, by decide⟩,
  ⟨f_173_200, f_23_25, 7, by decide, 485, 369, by decide⟩,
  ⟨f_23_25, f_967_1000, 7, by decide, 7035, 715, by decide⟩,
  ⟨f_967_1000, f_B_high, 7, by decide, 1171254, 753, by decide⟩
]

-- Pure kernel `decide` certificates (ZERO `native_decide`!).
private theorem lowCells_verified :
    lowCells.all (checkQuarticCell N23 hN23 T_low S_low 19 32) = true := by
  decide

private theorem midCells_verified :
    midCells.all (checkQuarticCell N23 hN23 T_mid S_mid 25 51) = true := by
  decide

private theorem highCells_verified :
    highCells.all (checkQuarticCell N23 hN23 T_high S_high 29 76) = true := by
  decide

/-! ## 4. Regime eliminations (low, middle, high) -/

/-- Low-regime elimination: no `FranklHeightSix.IsMinimum 6 F` can have `n ≥ 23,000`, `t ≤ 12 n`,
and a rank-2 line of size `> 0.02607 n`. -/
theorem regime_low_impossible {F : Finset (Finset ℕ)}
    (hF : FranklHeightSix.IsMinimum 6 F)
    (hn : 23000 ≤ (FranklHeightSix.ground F).card)
    (ht_up : ((F.card / 2 : ℕ) : ℝ) ≤ 12 * ((FranklHeightSix.ground F).card : ℝ))
    {H : Finset ℕ} (hH : H ∈ complementFamily F)
    (hrH : chainRank (complementFamily F) H = 2)
    (hH_gt : (2607 / 100000 : ℝ) * ((FranklHeightSix.ground F).card : ℝ) < (H.card : ℝ)) :
    False := by
  set n := (FranklHeightSix.ground F).card
  have hn_r : (23000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH3 : 3 ≤ H.card := by
    have : (3 : ℝ) < (H.card : ℝ) := by linarith
    exact_mod_cast (le_of_lt this)
  set S_ex : ℝ := 1 - (1 + (12 : ℝ) * (1 + 1 / ((2607 / 100000 : ℝ) * (23000 : ℕ) - 1))) /
      ((2607 / 100000 : ℝ) * (23000 : ℕ))
  have hS_lo_le : S_low.toReal ≤ S_ex := by
    simp only [S_low, PFrac.toReal_mkNat, S_ex]; norm_num
  have hS_gt_B : 1 - (2607 / 100000 : ℝ) < S_ex := by
    have : 1 - (2607 / 100000 : ℝ) < S_low.toReal := by simp only [S_low, PFrac.toReal_mkNat]; norm_num
    linarith
  obtain ⟨ℬ, D, s, q, hℬne, hb_le, hs_ex, hoverlap⟩ :=
    ProjectedGeometry.projected_quotient_of_long_line hF (N := 23000) (by decide) hn
      (T := 12) (K := 2607 / 100000) (S := S_ex) (by norm_num) (by norm_num) (by norm_num)
      rfl hS_gt_B ht_up hH hrH hH_gt hH3
  have hs_lo : S_low.toReal * (n : ℝ) ≤ (s : ℝ) := by
    have : S_low.toReal * (n : ℝ) ≤ S_ex * (n : ℝ) := mul_le_mul_of_nonneg_right hS_lo_le (by positivity)
    linarith
  have hS_eq : S_low.toReal = (24457 / 25000 : ℝ) := by simp [S_low, PFrac.toReal_mkNat]
  have hT_eq : T_low.toReal = (12 : ℝ) := by simp [T_low, PFrac.toReal_ofNat]
  -- Split on `b / n` in `(0, 1/50]`, `[1/50, 3/25]`, `[3/25, B]`.
  by_cases htiny : (ℬ.card : ℝ) ≤ (1 / 50 : ℝ) * (n : ℝ)
  · exact ProjectedGeometry.tiny_cubic_contradiction q hℬne (N := 23000) (by decide) hn
      (T := 12) (S := 24457 / 25000) (by norm_num) htiny (hS_eq ▸ hs_lo) hoverlap
      (by norm_num) (by norm_num) (by norm_num)
  · push Not at htiny
    by_cases hmid : (ℬ.card : ℝ) ≤ (3 / 25 : ℝ) * (n : ℝ)
    · have hb19 : 19 ≤ ℬ.card := by
        have : (19 : ℝ) < (ℬ.card : ℝ) := by linarith
        exact_mod_cast (le_of_lt this)
      have hh19 : (D.card : ℝ) ≤ (19 * (12 : ℝ) / 18 + 19 * (3 / 25 : ℝ) / 2) * (n : ℝ) := by
        have ho := hoverlap 19 (by decide) hb19
        norm_num at ho ⊢; linarith
      exact ProjectedGeometry.cubic_cell_contradiction q (N := 23000) (by decide) hn
        (l := 1 / 50) (u := 3 / 25) (S := 24457 / 25000)
        (H_val := 19 * 12 / 18 + 19 * (3 / 25) / 2) (by norm_num) (by norm_num) (by norm_num)
        (le_of_lt htiny) hmid (hS_eq ▸ hs_lo) hh19 (cap := 16)
        (by norm_num) (by norm_num) (by norm_num)
    · push Not at hmid
      have hb7 : 7 ≤ ℬ.card := by
        have : (7 : ℝ) < (ℬ.card : ℝ) := by linarith
        exact_mod_cast (le_of_lt this)
      have hh0 : (D.card : ℝ) ≤ (6 * (12 : ℝ) / 5 + 6 * (97393 / 100000 : ℝ) / 2) * (n : ℝ) := by
        have ho := hoverlap 6 (by decide) (by omega)
        norm_num at ho hb_le ⊢; linarith
      have hheavy_lt : (D.filter (fun L => chainRank D L = 2 ∧ 300 ≤ L.card)).card < 19 :=
        ProjectedGeometry.lines_card_lt_of_bonferroni q (N := 23000) (by decide) hn
          (S := 24457 / 25000) (H_val := 6 * 12 / 5 + 6 * (97393 / 100000) / 2) (by norm_num)
          (hS_eq ▸ hs_lo) hh0 (thr := 300) (q_forbid := 19) (by decide)
          (by have hch : (19 : ℕ).choose 2 = 171 := (by decide); rw [hch]; norm_num)
      have hlong_lt : (D.filter (fun L => chainRank D L = 2 ∧ 40 ≤ L.card)).card < 32 :=
        ProjectedGeometry.lines_card_lt_of_bonferroni q (N := 23000) (by decide) hn
          (S := 24457 / 25000) (H_val := 6 * 12 / 5 + 6 * (97393 / 100000) / 2) (by norm_num)
          (hS_eq ▸ hs_lo) hh0 (thr := 40) (q_forbid := 32) (by decide)
          (by have hch : (32 : ℕ).choose 2 = 496 := (by decide); rw [hch]; norm_num)
      refine quartic_cells_eliminate q hN23 hn hs_lo (by simpa only [hT_eq] using hoverlap)
        hheavy_lt hlong_lt lowCells lowCells_verified ?_ ?_
      · intro c hc; simp only [lowCells, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> (dsimp only; omega)
      · by_cases h1 : (ℬ.card : ℝ) ≤ f_189_250.toReal * (n : ℝ)
        · exact ⟨⟨f12, f_189_250, 7, by decide, 74, 74, by decide⟩, by simp [lowCells],
            by simp only [f12, PFrac.toReal_mkNat]; norm_num; linarith, h1⟩
        · exact ⟨⟨f_189_250, f_B_low, 6, by decide, 3808, 571, by decide⟩, by simp [lowCells],
            le_of_not_ge h1, by simp only [f_B_low, PFrac.toReal_mkNat]; norm_num; linarith⟩

/-- Middle-regime elimination: no `FranklHeightSix.IsMinimum 6 F` can have `n ≥ 23,000`,
`t ≤ 15.9 n`, and a rank-2 line of size `> 0.02925 n`. -/
theorem regime_mid_impossible {F : Finset (Finset ℕ)}
    (hF : FranklHeightSix.IsMinimum 6 F)
    (hn : 23000 ≤ (FranklHeightSix.ground F).card)
    (ht_up : ((F.card / 2 : ℕ) : ℝ) ≤ (159 / 10 : ℝ) * ((FranklHeightSix.ground F).card : ℝ))
    {H : Finset ℕ} (hH : H ∈ complementFamily F)
    (hrH : chainRank (complementFamily F) H = 2)
    (hH_gt : (2925 / 100000 : ℝ) * ((FranklHeightSix.ground F).card : ℝ) < (H.card : ℝ)) :
    False := by
  set n := (FranklHeightSix.ground F).card
  have hn_r : (23000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH3 : 3 ≤ H.card := by
    have : (3 : ℝ) < (H.card : ℝ) := by linarith
    exact_mod_cast (le_of_lt this)
  set S_ex : ℝ := 1 - (1 + (159 / 10 : ℝ) * (1 + 1 / ((2925 / 100000 : ℝ) * (23000 : ℕ) - 1))) /
      ((2925 / 100000 : ℝ) * (23000 : ℕ))
  have hS_lo_le : S_mid.toReal ≤ S_ex := by
    simp only [S_mid, PFrac.toReal_mkNat, S_ex]; norm_num
  have hS_gt_B : 1 - (2925 / 100000 : ℝ) < S_ex := by
    have : 1 - (2925 / 100000 : ℝ) < S_mid.toReal := by simp only [S_mid, PFrac.toReal_mkNat]; norm_num
    linarith
  obtain ⟨ℬ, D, s, q, hℬne, hb_le, hs_ex, hoverlap⟩ :=
    ProjectedGeometry.projected_quotient_of_long_line hF (N := 23000) (by decide) hn
      (T := 159 / 10) (K := 2925 / 100000) (S := S_ex) (by norm_num) (by norm_num) (by norm_num)
      rfl hS_gt_B ht_up hH hrH hH_gt hH3
  have hs_lo : S_mid.toReal * (n : ℝ) ≤ (s : ℝ) := by
    have : S_mid.toReal * (n : ℝ) ≤ S_ex * (n : ℝ) := mul_le_mul_of_nonneg_right hS_lo_le (by positivity)
    linarith
  have hS_eq : S_mid.toReal = (24371 / 25000 : ℝ) := by simp [S_mid, PFrac.toReal_mkNat]
  have hT_eq : T_mid.toReal = (159 / 10 : ℝ) := by simp [T_mid, PFrac.toReal_mkNat]
  by_cases htiny : (ℬ.card : ℝ) ≤ (1 / 50 : ℝ) * (n : ℝ)
  · exact ProjectedGeometry.tiny_cubic_contradiction q hℬne (N := 23000) (by decide) hn
      (T := 159 / 10) (S := 24371 / 25000) (by norm_num) htiny (hS_eq ▸ hs_lo) hoverlap
      (by norm_num) (by norm_num) (by norm_num)
  · push Not at htiny
    by_cases hmid : (ℬ.card : ℝ) ≤ (3 / 25 : ℝ) * (n : ℝ)
    · have hb19 : 19 ≤ ℬ.card := by
        have : (19 : ℝ) < (ℬ.card : ℝ) := by linarith
        exact_mod_cast (le_of_lt this)
      have hh19 : (D.card : ℝ) ≤ (19 * (159 / 10 : ℝ) / 18 + 19 * (3 / 25 : ℝ) / 2) * (n : ℝ) := by
        have ho := hoverlap 19 (by decide) hb19
        norm_num at ho ⊢; linarith
      exact ProjectedGeometry.cubic_cell_contradiction q (N := 23000) (by decide) hn
        (l := 1 / 50) (u := 3 / 25) (S := 24371 / 25000)
        (H_val := 19 * (159 / 10) / 18 + 19 * (3 / 25) / 2) (by norm_num) (by norm_num) (by norm_num)
        (le_of_lt htiny) hmid (hS_eq ▸ hs_lo) hh19 (cap := 20)
        (by norm_num) (by norm_num) (by norm_num)
    · push Not at hmid
      have hb10 : 10 ≤ ℬ.card := by
        have : (10 : ℝ) < (ℬ.card : ℝ) := by linarith
        exact_mod_cast (le_of_lt this)
      have hh0 : (D.card : ℝ) ≤ (7 * (159 / 10 : ℝ) / 6 + 7 * (3883 / 4000 : ℝ) / 2) * (n : ℝ) := by
        have ho := hoverlap 7 (by decide) (by omega)
        norm_num at ho hb_le ⊢; linarith
      have hheavy_lt : (D.filter (fun L => chainRank D L = 2 ∧ 300 ≤ L.card)).card < 25 :=
        ProjectedGeometry.lines_card_lt_of_bonferroni q (N := 23000) (by decide) hn
          (S := 24371 / 25000) (H_val := 7 * (159 / 10) / 6 + 7 * (3883 / 4000) / 2) (by norm_num)
          (hS_eq ▸ hs_lo) hh0 (thr := 300) (q_forbid := 25) (by decide)
          (by have hch : (25 : ℕ).choose 2 = 300 := (by decide); rw [hch]; norm_num)
      have hlong_lt : (D.filter (fun L => chainRank D L = 2 ∧ 40 ≤ L.card)).card < 51 :=
        ProjectedGeometry.lines_card_lt_of_bonferroni q (N := 23000) (by decide) hn
          (S := 24371 / 25000) (H_val := 7 * (159 / 10) / 6 + 7 * (3883 / 4000) / 2) (by norm_num)
          (hS_eq ▸ hs_lo) hh0 (thr := 40) (q_forbid := 51) (by decide)
          (by have hch : (51 : ℕ).choose 2 = 1275 := (by decide); rw [hch]; norm_num)
      refine quartic_cells_eliminate q hN23 hn hs_lo (by simpa only [hT_eq] using hoverlap)
        hheavy_lt hlong_lt midCells midCells_verified ?_ ?_
      · intro c hc; simp only [midCells, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> (dsimp only; omega)
      · by_cases h1 : (ℬ.card : ℝ) ≤ f_427_1000.toReal * (n : ℝ)
        · exact ⟨⟨f12, f_427_1000, 10, by decide, 35, 36, by decide⟩, by simp [midCells],
            by simp only [f12, PFrac.toReal_mkNat]; norm_num; linarith, h1⟩
        · by_cases h2 : (ℬ.card : ℝ) ≤ f_47_50.toReal * (n : ℝ)
          · exact ⟨⟨f_427_1000, f_47_50, 7, by decide, 614, 408, by decide⟩, by simp [midCells],
              le_of_not_ge h1, h2⟩
          · exact ⟨⟨f_47_50, f_B_mid, 7, by decide, 5136, 651, by decide⟩, by simp [midCells],
              le_of_not_ge h2, by simp only [f_B_mid, PFrac.toReal_mkNat]; norm_num; linarith⟩

/-- High-regime elimination: no `FranklHeightSix.IsMinimum 6 F` can have `n ≥ 23,000`, `t ≤ 19 n`,
and a rank-2 line of size `> 0.02952 n`. -/
theorem regime_high_impossible {F : Finset (Finset ℕ)}
    (hF : FranklHeightSix.IsMinimum 6 F)
    (hn : 23000 ≤ (FranklHeightSix.ground F).card)
    (ht_up : ((F.card / 2 : ℕ) : ℝ) ≤ 19 * ((FranklHeightSix.ground F).card : ℝ))
    {H : Finset ℕ} (hH : H ∈ complementFamily F)
    (hrH : chainRank (complementFamily F) H = 2)
    (hH_gt : (2952 / 100000 : ℝ) * ((FranklHeightSix.ground F).card : ℝ) < (H.card : ℝ)) :
    False := by
  set n := (FranklHeightSix.ground F).card
  have hn_r : (23000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH3 : 3 ≤ H.card := by
    have : (3 : ℝ) < (H.card : ℝ) := by linarith
    exact_mod_cast (le_of_lt this)
  set S_ex : ℝ := 1 - (1 + (19 : ℝ) * (1 + 1 / ((2952 / 100000 : ℝ) * (23000 : ℕ) - 1))) /
      ((2952 / 100000 : ℝ) * (23000 : ℕ))
  have hS_lo_le : S_high.toReal ≤ S_ex := by
    simp only [S_high, PFrac.toReal_mkNat, S_ex]; norm_num
  have hS_gt_B : 1 - (2952 / 100000 : ℝ) < S_ex := by
    have : 1 - (2952 / 100000 : ℝ) < S_high.toReal := by simp only [S_high, PFrac.toReal_mkNat]; norm_num
    linarith
  obtain ⟨ℬ, D, s, q, hℬne, hb_le, hs_ex, hoverlap⟩ :=
    ProjectedGeometry.projected_quotient_of_long_line hF (N := 23000) (by decide) hn
      (T := 19) (K := 2952 / 100000) (S := S_ex) (by norm_num) (by norm_num) (by norm_num)
      rfl hS_gt_B ht_up hH hrH hH_gt hH3
  have hs_lo : S_high.toReal * (n : ℝ) ≤ (s : ℝ) := by
    have : S_high.toReal * (n : ℝ) ≤ S_ex * (n : ℝ) := mul_le_mul_of_nonneg_right hS_lo_le (by positivity)
    linarith
  have hS_eq : S_high.toReal = (970501 / 1000000 : ℝ) := by simp [S_high, PFrac.toReal_mkNat]
  have hT_eq : T_high.toReal = (19 : ℝ) := by simp [T_high, PFrac.toReal_ofNat]
  by_cases htiny : (ℬ.card : ℝ) ≤ (1 / 50 : ℝ) * (n : ℝ)
  · exact ProjectedGeometry.tiny_cubic_contradiction q hℬne (N := 23000) (by decide) hn
      (T := 19) (S := 970501 / 1000000) (by norm_num) htiny (hS_eq ▸ hs_lo) hoverlap
      (by norm_num) (by norm_num) (by norm_num)
  · push Not at htiny
    by_cases hmid : (ℬ.card : ℝ) ≤ (3 / 25 : ℝ) * (n : ℝ)
    · have hb19 : 19 ≤ ℬ.card := by
        have : (19 : ℝ) < (ℬ.card : ℝ) := by linarith
        exact_mod_cast (le_of_lt this)
      have hh19 : (D.card : ℝ) ≤ (19 * (19 : ℝ) / 18 + 19 * (3 / 25 : ℝ) / 2) * (n : ℝ) := by
        have ho := hoverlap 19 (by decide) hb19
        norm_num at ho ⊢; linarith
      exact ProjectedGeometry.cubic_cell_contradiction q (N := 23000) (by decide) hn
        (l := 1 / 50) (u := 3 / 25) (S := 970501 / 1000000)
        (H_val := 19 * 19 / 18 + 19 * (3 / 25) / 2) (by norm_num) (by norm_num) (by norm_num)
        (le_of_lt htiny) hmid (hS_eq ▸ hs_lo) hh19 (cap := 24)
        (by norm_num) (by norm_num) (by norm_num)
    · push Not at hmid
      have hb13 : 13 ≤ ℬ.card := by
        have : (13 : ℝ) < (ℬ.card : ℝ) := by linarith
        exact_mod_cast (le_of_lt this)
      have hh0 : (D.card : ℝ) ≤ (7 * (19 : ℝ) / 6 + 7 * (12131 / 12500 : ℝ) / 2) * (n : ℝ) := by
        have ho := hoverlap 7 (by decide) (by omega)
        norm_num at ho hb_le ⊢; linarith
      have hheavy_lt : (D.filter (fun L => chainRank D L = 2 ∧ 300 ≤ L.card)).card < 29 :=
        ProjectedGeometry.lines_card_lt_of_bonferroni q (N := 23000) (by decide) hn
          (S := 970501 / 1000000) (H_val := 7 * 19 / 6 + 7 * (12131 / 12500) / 2) (by norm_num)
          (hS_eq ▸ hs_lo) hh0 (thr := 300) (q_forbid := 29) (by decide)
          (by have hch : (29 : ℕ).choose 2 = 406 := (by decide); rw [hch]; norm_num)
      have hlong_lt : (D.filter (fun L => chainRank D L = 2 ∧ 40 ≤ L.card)).card < 76 :=
        ProjectedGeometry.lines_card_lt_of_bonferroni q (N := 23000) (by decide) hn
          (S := 970501 / 1000000) (H_val := 7 * 19 / 6 + 7 * (12131 / 12500) / 2) (by norm_num)
          (hS_eq ▸ hs_lo) hh0 (thr := 40) (q_forbid := 76) (by decide)
          (by have hch : (76 : ℕ).choose 2 = 2850 := (by decide); rw [hch]; norm_num)
      refine quartic_cells_eliminate q hN23 hn hs_lo (by simpa only [hT_eq] using hoverlap)
        hheavy_lt hlong_lt highCells highCells_verified ?_ ?_
      · intro c hc; simp only [highCells, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
      · by_cases h1 : (ℬ.card : ℝ) ≤ f_267_1000.toReal * (n : ℝ)
        · exact ⟨⟨f12, f_267_1000, 13, by decide, 31, 32, by decide⟩, by simp [highCells],
            by simp only [f12, PFrac.toReal_mkNat]; norm_num; linarith, h1⟩
        · by_cases h2 : (ℬ.card : ℝ) ≤ f_539_1000.toReal * (n : ℝ)
          · exact ⟨⟨f_267_1000, f_539_1000, 9, by decide, 54, 55, by decide⟩, by simp [highCells],
              le_of_not_ge h1, h2⟩
          · by_cases h3 : (ℬ.card : ℝ) ≤ f_173_200.toReal * (n : ℝ)
            · exact ⟨⟨f_539_1000, f_173_200, 8, by decide, 233, 215, by decide⟩, by simp [highCells],
                le_of_not_ge h2, h3⟩
            · by_cases h4 : (ℬ.card : ℝ) ≤ f_23_25.toReal * (n : ℝ)
              · exact ⟨⟨f_173_200, f_23_25, 7, by decide, 485, 369, by decide⟩, by simp [highCells],
                  le_of_not_ge h3, h4⟩
              · by_cases h5 : (ℬ.card : ℝ) ≤ f_967_1000.toReal * (n : ℝ)
                · exact ⟨⟨f_23_25, f_967_1000, 7, by decide, 7035, 715, by decide⟩, by simp [highCells],
                    le_of_not_ge h4, h5⟩
                · exact ⟨⟨f_967_1000, f_B_high, 7, by decide, 1171254, 753, by decide⟩, by simp [highCells],
                    le_of_not_ge h5, by simp only [f_B_high, PFrac.toReal_mkNat]; norm_num; linarith⟩

/-! ## 5. Unconditional headline cutoff: `(FranklHeightSix.ground F).card < 23,000` -/

/-- **Unconditional 23,000 ground-label cutoff (`frankl-23000-cutoff.md`):**
Every smallest empty-set-free strict-majority Frankl counterexample of inclusion height at most 6
has strictly fewer than `23,000` ground labels. -/
theorem isMinimum_ground_lt_23000 {F : Finset (Finset ℕ)}
    (hF : FranklHeightSix.IsMinimum 6 F) :
    (FranklHeightSix.ground F).card < 23000 := by
  by_contra hge
  push Not at hge
  have hhm := HighMassCoplanar.isMinimum_high_mass_bound hF hge
  have heven : 2 * (F.card / 2) = F.card := hF.even_card
  have ht19 : F.card / 2 ≤ 19 * (FranklHeightSix.ground F).card := by omega
  by_cases hlow : F.card / 2 ≤ 12 * (FranklHeightSix.ground F).card
  · obtain ⟨L, hLG, hrL, hLgt⟩ := AmbientThirdIntersection.isMinimum_exists_long_line_low hF hge
    exact regime_low_impossible hF hge (by exact_mod_cast hlow) hLG hrL hLgt
  · by_cases hmid : 10 * (F.card / 2) ≤ 159 * (FranklHeightSix.ground F).card
    · obtain ⟨L, hLG, hrL, hLgt⟩ := AmbientThirdIntersection.isMinimum_exists_long_line_middle hF hge (by omega)
      have hmid_r : ((F.card / 2 : ℕ) : ℝ) ≤ (159 / 10 : ℝ) * ((FranklHeightSix.ground F).card : ℝ) := by
        have : 10 * ((F.card / 2 : ℕ) : ℝ) ≤ 159 * ((FranklHeightSix.ground F).card : ℝ) := by exact_mod_cast hmid
        linarith
      exact regime_mid_impossible hF hge hmid_r hLG hrL hLgt
    · obtain ⟨L, hLG, hrL, hLgt⟩ := AmbientThirdIntersection.isMinimum_exists_long_line_high hF hge (by omega)
      exact regime_high_impossible hF hge (by exact_mod_cast ht19) hLG hrL hLgt

/-- Immediate corollary: `(FranklHeightSix.ground F).card < 24,000` (`frankl-24000-cutoff.md`). -/
theorem isMinimum_ground_lt_24000 {F : Finset (Finset ℕ)}
    (hF : FranklHeightSix.IsMinimum 6 F) :
    (FranklHeightSix.ground F).card < 24000 :=
  lt_trans (isMinimum_ground_lt_23000 hF) (by decide)

/-- Immediate corollary: `(FranklHeightSix.ground F).card < 26,000` (`frankl-26000-cutoff.md`). -/
theorem isMinimum_ground_lt_26000 {F : Finset (Finset ℕ)}
    (hF : FranklHeightSix.IsMinimum 6 F) :
    (FranklHeightSix.ground F).card < 26000 :=
  lt_trans (isMinimum_ground_lt_23000 hF) (by decide)

/-- Immediate corollary: `(FranklHeightSix.ground F).card < 35,000` (`frankl-35000-cutoff.md`). -/
theorem isMinimum_ground_lt_35000 {F : Finset (Finset ℕ)}
    (hF : FranklHeightSix.IsMinimum 6 F) :
    (FranklHeightSix.ground F).card < 35000 :=
  lt_trans (isMinimum_ground_lt_23000 hF) (by decide)

/-- Immediate corollary: `(FranklHeightSix.ground F).card < 50,000` (`frankl-50000-cutoff.md`). -/
theorem isMinimum_ground_lt_50000 {F : Finset (Finset ℕ)}
    (hF : FranklHeightSix.IsMinimum 6 F) :
    (FranklHeightSix.ground F).card < 50000 :=
  lt_trans (isMinimum_ground_lt_23000 hF) (by decide)

/-- Immediate corollary: `(FranklHeightSix.ground F).card < 80,000` (`frankl-80000-cutoff.md`). -/
theorem isMinimum_ground_lt_80000 {F : Finset (Finset ℕ)}
    (hF : FranklHeightSix.IsMinimum 6 F) :
    (FranklHeightSix.ground F).card < 80000 :=
  lt_trans (isMinimum_ground_lt_23000 hF) (by decide)

/-- Immediate corollary: `(FranklHeightSix.ground F).card < 990,000` (`frankl-990000-cutoff.md`). -/
theorem isMinimum_ground_lt_990000 {F : Finset (Finset ℕ)}
    (hF : FranklHeightSix.IsMinimum 6 F) :
    (FranklHeightSix.ground F).card < 990000 :=
  lt_trans (isMinimum_ground_lt_23000 hF) (by decide)

/-- Immediate corollary: `(FranklHeightSix.ground F).card < 64,000,000` (`frankl-plane-cap-64m.md`). -/
theorem isMinimum_ground_lt_64000000 {F : Finset (Finset ℕ)}
    (hF : FranklHeightSix.IsMinimum 6 F) :
    (FranklHeightSix.ground F).card < 64000000 :=
  lt_trans (isMinimum_ground_lt_23000 hF) (by decide)

end ProjectedCertificates

end FranklHeightSixRestrictions
