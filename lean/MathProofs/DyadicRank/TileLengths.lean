import MathProofs.DyadicRank.TileController
import Mathlib.Data.Nat.Size

/-! Size-driven tile selection. Bit lengths, shifts and bit extraction are
structural operations here. Only full-adder columns are counted. -/
namespace DyadicRank.TileController

variable {V : Type}

/-- Count the input once, retaining the carry even for a zero-width input. -/
def measure : List V → ℕ × ℕ
  | [] => (0, 0)
  | _ :: xs =>
    let a := measure xs
    let z := Bits.adc a.1.size a.1 0 1
    (z.1, a.2 + z.2)

theorem measure_spec (xs : List V) :
    (measure xs).1 = xs.length ∧ (measure xs).2 ≤ xs.length * xs.length.size := by
  induction xs with
  | nil => simp [measure]
  | cons x xs ih =>
    simp only [measure, ih.1, Bits.adc_spec _ xs.length 0 1 (Nat.lt_size_self _) (by positivity)
      (by decide), Nat.add_zero, List.length_cons, Nat.succ_mul]
    have h := Nat.size_le_size (Nat.le_succ xs.length)
    exact ⟨trivial, Nat.add_le_add (ih.2.trans (Nat.mul_le_mul_left _ h)) h⟩

/-- Reserve t copies of the width of R without first evaluating R^t. -/
def width (n R p : ℕ) := max n.size (R.size * (p-p/2))

theorem width_spec (n R p : ℕ) (hp : 2 ≤ p) :
    n < 2 ^ width n R p ∧ R^(p-p/2) < 2 ^ width n R p := by
  refine ⟨Nat.size_le.mp (le_max_left _ _), ?_⟩
  have h := Nat.pow_lt_pow_left (Nat.lt_size_self R) (show p-p/2 ≠ 0 by omega)
  rw [← pow_mul] at h
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

def halves (b S : ℕ) : (ℕ × ℕ) × ℕ :=
  let r := Bits.adc b (S/2) 0 (S%2)
  ((S/2,r.1),r.2)

theorem halves_spec (b S : ℕ) (hs : S < 2^b) :
    halves b S = ((S/2,S-S/2),b) := by
  simp only [halves, Bits.adc_spec b (S/2) 0 (S%2) (by omega) (by positivity) (by omega)]
  congr 2
  omega

/-- Materialize the selected triples without traversing sublists. -/
inductive Plan where
  | leaf
  | split (dims : ℕ × ℕ × ℕ) (l r : Plan)

noncomputable def Plan.cost (w : ℝ) : Plan → ℝ
  | .leaf => 0
  | .split z l r => price w z + l.cost w + r.cost w

def build (b R U T : ℕ) : ℕ → ℕ → Plan × ℕ
  | 0, _ => (.leaf, 0)
  | d+1, S =>
    let g := below b 1 S
    if g.1 then
      let z := select b S R U T
      let a := halves b S
      let l := build b R U T d a.1.1
      let r := build b R U T d a.1.2
      (.split z.1 l.1 r.1, g.2 + z.2 + a.2 + l.2 + r.2)
    else (.leaf,g.2)

theorem build_spec (b R p : ℕ) (w : ℝ) (d : ℕ) (xs : List V)
    (hr : 1 ≤ R) (hb : R < 2^b) (hu : R^(p/2) < 2^b) (hn : xs.length < 2^b) :
    let z := build b R (R^(p/2)) (R^(p-p/2)) d xs.length
    z.1.cost w = treeTiles R p w d xs ∧ z.2 ≤ b + (xs.length-1)*(5*b) := by
  induction d generalizing xs with
  | zero => simp [build, Plan.cost, treeTiles]
  | succ d ih =>
    dsimp only
    rw [build, treeTiles]
    simp only [below_spec b 1 _ (hr.trans_lt hb) hn, decide_eq_true_eq]
    by_cases h : xs.length ≤ 1
    · simp [h, Nat.not_lt.mpr h, Plan.cost]
    have hl : (left xs).length = xs.length / 2 := by
      simp [left, Nat.min_eq_left (Nat.div_le_self _ _)]
    have hh : (right xs).length = xs.length - xs.length / 2 := by simp [right]
    obtain ⟨el,cl⟩ := ih (left xs) (by omega)
    obtain ⟨er,cr⟩ := ih (right xs) (by omega)
    obtain ⟨ez,cz⟩ := Prod.mk.inj (select_spec b xs.length R p w hn hb hu)
    simp only [ite_eq_left (Nat.lt_of_not_ge h), ite_eq_right h, halves_spec b _ hn, ← hl,
      Plan.cost, ez, cz, el]
    rw [hl, ← hh, er]
    refine ⟨rfl, ?_⟩
    rw [hl] at cl
    have eq : xs.length-1 = (xs.length/2-1) + ((right xs).length-1) + 1 := by omega
    rw [eq, Nat.add_mul, Nat.add_mul, one_mul]
    omega

/-- One list count, two shared powers and a size-only recursion. -/
def compile (R p d : ℕ) (xs : List V) : Plan × ℕ :=
  let a := measure xs
  let b := width a.1 R p
  let u := power b R (p/2)
  let t := power b R (p-p/2)
  let z := build b R u.1 t.1 d a.1
  (z.1, a.2 + (u.2 + t.2) + z.2)

theorem compile_spec (R p d : ℕ) (xs : List V) (w : ℝ)
    (hr : 1 ≤ R) (hp : 2 ≤ p) :
    let n := xs.length
    let b := width n R p
    let z := compile R p d xs
    z.1.cost w = treeTiles R p w d xs ∧
    z.2 ≤ n*n.size + p*(2*b*b) + (b + (n-1)*(5*b)) := by
  let b := width xs.length R p
  obtain ⟨hn,ht⟩ := width_spec xs.length R p hp
  have hu := lt_of_le_of_lt (Nat.pow_le_pow_right hr (show p/2 ≤ p-p/2 by omega)) ht
  have hb : R < 2^b := lt_of_le_of_lt (by
    simpa using Nat.pow_le_pow_right hr (show 1 ≤ p/2 by omega)) hu
  obtain ⟨he,hc⟩ := build_spec b R p w d xs hr hb hu hn
  obtain ⟨em,cm⟩ := measure_spec xs
  simp only [compile, em, power_spec _ R _ hr hu, power_spec _ R _ hr ht,
    ← Nat.add_mul, show p/2 + (p-p/2) = p by omega]
  exact ⟨he, Nat.add_le_add (Nat.add_le_add_right cm _) hc⟩

theorem compile_cost_le (R p d : ℕ) (xs : List V) (w : ℝ)
    (hr : 1 ≤ R) (hp : 2 ≤ p) (hw : 2 ≤ w) :
    (compile R p d xs).1.cost w ≤ 4 * (d * (xs.length : ℝ) * (R : ℝ) ^ exponent p w) := by
  rw [(compile_spec R p d xs w hr hp).1]
  exact treeTiles_le R p w (by exact_mod_cast hr) hp hw d xs

end DyadicRank.TileController
