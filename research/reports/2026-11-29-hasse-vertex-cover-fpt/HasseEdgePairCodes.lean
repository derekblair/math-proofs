import HasseEdgePairDepth
import HasseEdgeResidues

/-! Recover a polynomial for each cancelling pair. The six balanced
digits only suggest coefficients. Check both the exact encoding and a
bound on the whole interval before using the valuation sum. -/
namespace HasseCounting.Stack.Minor.Dyadic
open Residue
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 400

def digit (x : ℤ) := (x + 2^327) % (base : ℤ) - 2^327
def carry (x : ℤ) := (x - digit x) / (base : ℤ)

def decode (x : ℤ) : Poly :=
  let a := carry x
  let b := carry a
  let c := carry b
  let d := carry c
  ⟨digit x, digit a, digit b, digit c, digit d, carry d⟩

def height (p : Poly) : ℤ :=
  |p.c0| + 60555268 * (|p.c1| + 60555268 * (|p.c2| + 60555268 *
    (|p.c3| + 60555268 * (|p.c4| + 60555268 * |p.c5|))))

theorem eval_height (p : Poly) {t : ℕ} (ht : t ≤ 60555268) :
    |eval p t| ≤ height p := by
  have step (a : ℤ) {b v : ℤ} (h : |b| ≤ v) :
      |a + t*b| ≤ |a| + 60555268*v := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg t)]
    exact mul_le_mul (by exact_mod_cast ht) h (abs_nonneg _) (by decide)
  exact step _ (step _ (step _ (step _ (step _ le_rfl))))

theorem eval_congr (p : Poly) (t : ℕ) :
    Int.ModEq ((base : ℤ)-t) (eval p base) (eval p t) := by
  let m := (base : ℤ)-t
  have arg : Int.ModEq m (base : ℤ) (t : ℤ) := by
    change (base : ℤ) % ((base : ℤ)-t) = (t : ℤ) % ((base : ℤ)-t)
    symm
    rw [Int.emod_eq_add_self_emod, show (t : ℤ) + ((base : ℤ)-t) = base by omega]
  have step (a : ℤ) {b c : ℤ} (h : Int.ModEq m b c) :
      Int.ModEq m (a + (base : ℤ)*b) (a + t*c) :=
    (show Int.ModEq m a a by rfl).add (arg.mul h)
  exact step _ (step _ (step _ (step _ (step _ (by rfl)))))

theorem read_code {t : ℕ} (ht : t ≤ 60555268) {x y : ℤ}
    (eq : Int.ModEq ((base : ℤ)-t) x y) (fit : |y| < 2^318) :
    recover t x = y := by
  have same : (x + 2^320) % ((base : ℤ)-t) = (y + 2^320) % ((base : ℤ)-t) :=
    eq.add (show Int.ModEq ((base : ℤ)-t) (2^320) (2^320) by rfl)
  have room : (2:ℤ)^318 + 2^320 + 60555268 < (base : ℤ) := by decide
  obtain ⟨lo,hi⟩ := abs_lt.mp fit
  have lower : 0 ≤ y + (2:ℤ)^320 := by omega
  have upper : y + (2:ℤ)^320 < (base : ℤ) - t := by omega
  rw [recover, same, Int.emod_eq_of_lt lower upper]
  omega

def valid (x : ℤ) :=
  decide (eval (decode x) base = x ∧ height (decode x) < 2^318)

def price (x : ℤ) :=
  ∑ i ∈ Finset.range 60555267, fastInspection 320 (recover (i+2) x)

theorem code_pair (x : ℤ) (ok : valid x = true) :
    price x + price (-x) + fast (decode x) = 19498795974 := by
  simp only [valid, decide_eq_true_eq] at ok
  obtain ⟨code, size⟩ := ok
  rw [price, price, fast_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have full : (∑ _i ∈ Finset.range 60555267, (322:ℕ)) = 19498795974 := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  refine Eq.trans (Finset.sum_congr rfl ?_) full
  intro i hi
  have bound := Finset.mem_range.mp hi
  have ht : i+2 ≤ 60555268 := by omega
  have fit := (eval_height (decode x) ht).trans_lt size
  have eq := eval_congr (decode x) (i+2)
  rw [code] at eq
  rw [read_code ht eq fit, read_code ht eq.neg (by rwa [abs_neg])]
  exact pair_depth _ fit

end HasseCounting.Stack.Minor.Dyadic
