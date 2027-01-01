import HasseEdgePairCodes
import HasseEdgePolynomials

/-! The visits left after cancellation have positive tails. Check the
proposed normalization, starting point and range at the two endpoints.
Nonnegative Horner suffixes at the first point propagate to its right. -/
namespace HasseCounting.Stack.Minor.Tails
open Residue
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 400

structure Job where
  coeffs : List ℤ
  first : ℕ
  deriving DecidableEq

-- Eight binary probes propose a bit length in 1,…,256. The endpoint
-- comparison in fits checks that this width is sufficient.
private def probe : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a+1
  | k+1, n, a =>
    let mid := a + 2^k
    probe k n (if n < 2^mid then a else mid)

def Job.width (j : Job) := probe 8 (Pivot.value 60555268 j.coeffs).toNat 0

private def digits : ℕ → ℤ → List ℤ
  | 0, _ => []
  | k+1, x => if x = 0 then [] else Dyadic.digit x :: digits k (Dyadic.carry x)

private def exponent : List ℤ → ℕ
  | [] => 318
  | a :: p => min (Dyadic.depth 318 a) (exponent p)

private def coefficients (x : ℤ) := digits 7 x

def scale (x : ℤ) : ℕ := 2 ^ exponent (coefficients x)

/-- A trial point above the triangle bound. Correctness depends only on
the checks below, including the exact code identity after division. -/
def job (x : ℤ) : Job :=
  let p := (coefficients x).map (· / (scale x : ℤ))
  let r := p.reverse
  let lower := (r.tail.map Int.natAbs).sum
  ⟨p, max 2 (1 + lower / (r.headD 0).natAbs)⟩

private def rising (a : ℕ) : List ℤ → Bool
  | [] => true
  | c :: p => decide (0 ≤ Pivot.value a (c :: p)) && rising a p

private theorem increasing {a : ℕ} (p : List ℤ) (ok : rising a p = true)
    : ∀ {s t : ℕ}, a ≤ s → s ≤ t →
    0 ≤ Pivot.value s p ∧ Pivot.value s p ≤ Pivot.value t p := by
  induction p with
  | nil => simp [Pivot.value]
  | cons c p ih =>
    intro s t low le
    rw [rising, Bool.and_eq_true, decide_eq_true_eq] at ok
    have step (i j : ℕ) (hi : a ≤ i) (h : i ≤ j) :
        Pivot.value i (c :: p) ≤ Pivot.value j (c :: p) := by
      obtain ⟨pos,mono⟩ := ih ok.2 hi h
      rw [Pivot.value, Pivot.value]
      exact add_le_add le_rfl (mul_le_mul (by exact_mod_cast h) mono pos (Int.natCast_nonneg _))
    exact ⟨ok.1.trans (step a s le_rfl low), step s t low le⟩

def fits (x : ℤ) (j : Job) : Bool :=
  decide (2 ≤ j.first ∧ j.first ≤ 60555268 ∧
    (scale x : ℤ) * Pivot.value base j.coeffs = x ∧
    0 < Pivot.value j.first j.coeffs ∧
    (scale x : ℤ) * Pivot.value 60555268 j.coeffs < 2^222 ∧
    Pivot.value 60555268 j.coeffs < 2^j.width) &&
  rising j.first j.coeffs

private theorem congr_value (p : List ℤ) (t : ℕ) :
    Int.ModEq ((base : ℤ)-t) (Pivot.value base p) (Pivot.value t p) := by
  have arg : Int.ModEq ((base : ℤ)-t) (base : ℤ) (t : ℤ) := by
    change (base : ℤ) % ((base : ℤ)-t) = (t : ℤ) % ((base : ℤ)-t)
    symm
    rw [Int.emod_eq_add_self_emod, show (t : ℤ) + ((base : ℤ)-t) = base by omega]
  induction p with
  | nil => rfl
  | cons c p ih =>
    exact (show Int.ModEq ((base : ℤ)-t) c c by rfl).add (arg.mul ih)

theorem price_at {x : ℤ} {j : Job} (ok : fits x j = true)
    {t : ℕ} (lo : j.first ≤ t) (hi : t ≤ 60555268) :
    let z := Pivot.value t j.coeffs
    0 < z ∧ z < 2^j.width ∧ fastInspection 320 (recover t x) = ones z.toNat := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨_, _, code, start, stop, widthFit⟩, up⟩ := ok
  let z := Pivot.value t j.coeffs
  have pos : 0 < z := start.trans_le (increasing _ up le_rfl lo).2
  have factor : 0 < (scale x : ℤ) := by unfold scale; positivity
  have bounded : (scale x : ℤ) * z < 2^222 :=
    (mul_le_mul_of_nonneg_left (increasing _ up lo hi).2 factor.le).trans_lt stop
  have small : z < 2^j.width := (increasing _ up lo hi).2.trans_lt widthFit
  have eq : Int.ModEq ((base : ℤ)-t) x ((scale x : ℤ) * z) := by
    have h := (show Int.ModEq ((base : ℤ)-t) (scale x : ℤ) (scale x : ℤ) by rfl).mul
      (congr_value j.coeffs t)
    rwa [code] at h
  have prod := mul_pos factor pos
  have fit : |(scale x : ℤ) * z| < 2^318 := by
    rw [abs_of_pos prod]
    exact bounded.trans (by decide)
  refine ⟨pos, small, ?_⟩
  rw [Dyadic.read_code hi eq fit, fastInspection_eq, compactInspection,
    ite_eq_right prod.ne', ite_eq_right (not_lt.mpr prod.le), Int.natAbs_mul,
    Int.natAbs_natCast, scale, ones_scale]
  have same : z.natAbs = z.toNat := by omega
  exact congrArg ones same

end HasseCounting.Stack.Minor.Tails
