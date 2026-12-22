import MathProofs.DyadicRank.Tiles
import MathProofs.DyadicRank.Wide

/-! Word arithmetic for selecting the three tile schedules. Width, pattern
parameters, complements and carry-bit access are supplied as wiring. -/
namespace DyadicRank.TileController

def power (b R : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k+1 =>
    let a := power b R k
    let z := Wide.multiply b a.1 b R
    (z.1, a.2 + z.2)

theorem power_spec (b R k : ℕ) (hr : 1 ≤ R) (h : R^k < 2^b) :
    power b R k = (R^k, k * (2*b*b)) := by
  induction k with
  | zero => simp [power]
  | succ k ih =>
    have ha := lt_of_le_of_lt (Nat.pow_le_pow_right hr (Nat.le_succ k)) h
    have hb : R < 2^b := lt_of_le_of_lt (by
      simpa using Nat.pow_le_pow_right hr (show 1 ≤ k+1 by omega)) h
    rw [pow_succ] at h
    simp only [power, ih ha, Wide.multiply_spec b _ b _ ha hb h, pow_succ, Nat.succ_mul]

/-- The carry out of x + complement(y) + 1 is clear precisely for x < y. -/
def below (b x y : ℕ) : Bool × ℕ :=
  let a := Bits.adc b x (2^b - 1 - y) 1
  (decide (a.1 < 2^b), a.2)

theorem below_spec (b x y : ℕ) (hx : x < 2^b) (hy : y < 2^b) :
    below b x y = (decide (x < y), b) := by
  simp only [below, Bits.adc_spec b x (2^b - 1 - y) 1 hx (by omega) (by decide)]
  simp only [show x + (2^b - 1 - y) + 1 < 2^b ↔ x < y by omega]

/-- Outer lengths and tile side. Both comparisons run even on a small split. -/
def select (b S R U T : ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  let a := below b S R
  let c := below b S U
  (if a.1 then (S,R,S) else if c.1 then (S,S,R) else (S,T,U), a.2 + c.2)

noncomputable def price (w : ℝ) (z : ℕ × ℕ × ℕ) : ℝ :=
  tiled z.1 z.2.1 z.2.2 w

theorem select_spec (b S R p : ℕ) (w : ℝ) (hs : S < 2^b) (hr : R < 2^b)
    (hu : R^(p/2) < 2^b) :
    let z := select b S R (R^(p/2)) (R^(p-p/2))
    (price w z.1, z.2) = (tileCharge S R p w, 2*b) := by
  simp only [select, below_spec b _ _ hs hr, below_spec b _ _ hs hu,
    decide_eq_true_eq, tileCharge, ← Nat.cast_pow, Nat.cast_lt, two_mul]
  split_ifs <;> simp [price]

variable {V : Type}

/-- Evaluate the abstract price and count only the comparison columns. -/
noncomputable def schedule (b R U T : ℕ) (w : ℝ) : ℕ → List V → ℝ × ℕ
  | 0, _ => (0,0)
  | d+1, vs =>
    if vs.length ≤ 1 then (0,0) else
    let z := select b vs.length R U T
    let l := schedule b R U T w d (left vs)
    let r := schedule b R U T w d (right vs)
    (price w z.1 + l.1 + r.1, z.2 + l.2 + r.2)

theorem schedule_spec (b R p : ℕ) (w : ℝ) (d : ℕ) (vs : List V)
    (hr : R < 2^b) (hu : R^(p/2) < 2^b) (hn : vs.length < 2^b) :
    let z := schedule b R (R^(p/2)) (R^(p-p/2)) w d vs
    z.1 = treeTiles R p w d vs ∧ z.2 ≤ (vs.length-1)*(2*b) := by
  induction d generalizing vs with
  | zero => simp [schedule, treeTiles]
  | succ d ih =>
    dsimp only
    rw [schedule, treeTiles]
    split
    · simp
    next h =>
      have hl : (left vs).length = vs.length / 2 := by
        simp [left, Nat.min_eq_left (Nat.div_le_self _ _)]
      have hh : (right vs).length = vs.length - vs.length / 2 := by simp [right]
      obtain ⟨el,cl⟩ := ih (left vs) (by omega)
      obtain ⟨er,cr⟩ := ih (right vs) (by omega)
      obtain ⟨ez,cz⟩ := Prod.mk.inj (select_spec b vs.length R p w hn hr hu)
      dsimp only
      rw [el, er, ez, cz]
      refine ⟨rfl, (Nat.add_le_add (Nat.add_le_add_left cl _) cr).trans_eq ?_⟩
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_comm, ← Nat.succ_mul, show
        ((left vs).length - 1 + ((right vs).length - 1)).succ = vs.length - 1 by omega]

/-- Two fixed power loops are shared by all splits, including when s = t. -/
noncomputable def run (b R p : ℕ) (w : ℝ) (d : ℕ) (vs : List V) : ℝ × ℕ :=
  let u := power b R (p/2)
  let t := power b R (p-p/2)
  let z := schedule b R u.1 t.1 w d vs
  (z.1, u.2 + t.2 + z.2)

theorem run_spec (b R p : ℕ) (w : ℝ) (d : ℕ) (vs : List V)
    (hr : 1 ≤ R) (hp : 2 ≤ p) (ht : R^(p-p/2) < 2^b) (hn : vs.length < 2^b) :
    (run b R p w d vs).1 = treeTiles R p w d vs ∧
    (run b R p w d vs).2 ≤ p*(2*b*b) + (vs.length-1)*(2*b) := by
  have hu := lt_of_le_of_lt (Nat.pow_le_pow_right hr (show p/2 ≤ p-p/2 by omega)) ht
  have hb : R < 2^b := lt_of_le_of_lt (by
    simpa using Nat.pow_le_pow_right hr (show 1 ≤ p/2 by omega)) hu
  obtain ⟨he,hc⟩ := schedule_spec b R p w d vs hb hu hn
  simp only [run, power_spec b R _ hr hu, power_spec b R _ hr ht, ← Nat.add_mul,
    show p/2 + (p-p/2) = p by omega]
  exact ⟨he, Nat.add_le_add_left hc _⟩

end DyadicRank.TileController
