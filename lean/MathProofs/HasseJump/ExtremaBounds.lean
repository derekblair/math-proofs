import MathProofs.HasseJump.ExtremaAnswer

/-! # Sizes of the finite domains scanned at a union

These are cardinality bounds. They do not assume a cost model for
generating the orders, looking up rows or multiplying integers.
-/
namespace HasseJump.Extrema
open Finset Sheets Clique URMTreewidth
open scoped Classical
noncomputable section

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype K]

def merged (l r : Term V K) :=
  pins l.verts (ink l false) ∪ pins r.verts (ink r true)

theorem merged_pins (l r : Term V K) :
    (merged l r).card ≤ 4 * Fintype.card K := by
  have a := pins_bound l false
  have b := pins_bound r true
  exact (card_union_le _ _).trans (by omega)

theorem merged_orders (l r : Term V K) :
    let p := 4 * Fintype.card K
    Fintype.card (WeakOrder (merged l r)) ≤ (p+1)^p := by
  have h := merged_pins l r
  exact (order_bound _).trans ((Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _).trans
    (Nat.pow_le_pow_right (by omega) h))

def capacity (n k : ℕ) := (2*k+1)^(2*k) * 2^(2*k) * (n+1)

variable [Nonempty V] [Nonempty K] [Fintype V]

/-- One order per pair of input rows per requested output coordinate,
before any compatibility tests or zero skipping. -/
def candidates (l r : Term V K) (F : Later K) (b : Bool) :=
  (table (.fork l r) F b).length *
    ((table l F false).length * (table r F true).length *
      Fintype.card (WeakOrder (merged l r)))

theorem candidate_bound (l r : Term V K) (F : Later K) (b : Bool) :
    let k := Fintype.card K
    candidates l r F b ≤ capacity (Fintype.card V) k ^ 3 * (4*k+1)^(4*k) := by
  let m := capacity (Fintype.card V) (Fintype.card K)
  let p := 4 * Fintype.card K
  calc
    _ ≤ m * (m * m * (p+1)^p) :=
      Nat.mul_le_mul (table_length (.fork l r) F b)
        (Nat.mul_le_mul (Nat.mul_le_mul (table_length l F false) (table_length r F true))
          (merged_orders l r))
    _ = m^3 * (p+1)^p := by ring

omit [Fintype K] in
theorem product_bound {l r : Term V K} (h : (Term.fork l r).Valid) (F : Later K)
    {a b : Key (Ink K)} {x y : ℤ}
    (u : (a,x) ∈ table l F false) (v : (b,y) ∈ table r F true) :
    |x * y| ≤ ((l.verts.card : ℤ)+1)^l.verts.card * ((r.verts.card : ℤ)+1)^r.verts.card := by
  rw [abs_mul]
  exact mul_le_mul (entry_bound h.1 F false a x u) (entry_bound h.2.1 F true b y v)
    (abs_nonneg _) ((abs_nonneg x).trans (entry_bound h.1 F false a x u))

end
end HasseJump.Extrema
