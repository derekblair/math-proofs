import MathProofs.DyadicRank.WordProduct
import MathProofs.DyadicRank.TileLengths
import MathProofs.DyadicRank.TileController

/-! A rectangular multiply-add with one full inner dimension. Unused
lanes repeat the last valid row or column. Only arithmetic is charged. -/
noncomputable section
namespace DyadicRank.TileGrid
open Bits Matrix

section GridProofs
variable {a c d p : ℕ}

def count (n d : ℕ) := (n + d - 1) / d

theorem count_eq (n : ℕ) (hd : 0 < d) :
    count n d = ⌈(n : ℝ) / d⌉₊ := by
  have h (k : ℕ) : count n d ≤ k ↔ ⌈(n : ℝ) / d⌉₊ ≤ k := by
    rw [count, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul,
      Nat.ceil_le, div_le_iff₀ (by positivity : (0:ℝ) < d)]
    norm_cast
    omega
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

def block (hd : 0 < d) (i : Fin a) : Fin (count a d) :=
  ⟨i.val / d, by
    have h : a ≤ count a d * d := by
      have t := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((a+d-1)/d))
      rw [Nat.succ_mul] at t
      unfold count
      omega
    exact (Nat.div_lt_iff_lt_mul hd).mpr (i.isLt.trans_le h)⟩

def lane (hd : 0 < d) (i : Fin a) : Fin d := ⟨i.val % d, Nat.mod_lt _ hd⟩

def index (ha : 0 < a) (q : Fin (count a d)) (r : Fin d) : Fin a :=
  ⟨min (d*q.val + r.val) (a-1), by omega⟩

theorem index_block (ha : 0 < a) (hd : 0 < d) (i : Fin a) :
    index ha (block hd i) (lane hd i) = i := by
  apply Fin.ext
  simp only [index, block, lane, Nat.div_add_mod]
  omega

abbrev Grid := Array (Array (Array (Array ℕ) × ℕ))

def pack (M : Matrix (Fin d) (Fin d) ℕ × ℕ) :=
  (Array.ofFn fun i => Array.ofFn (M.1 i), M.2)

def run (b p : ℕ) (ha : 0 < a) (hc : 0 < c)
    (A : Matrix (Fin a) (Fin d) ℕ) (B : Matrix (Fin d) (Fin c) ℕ)
    (C : Matrix (Fin a) (Fin c) ℕ) : Grid :=
  Array.ofFn fun q : Fin (count a d) => Array.ofFn fun s : Fin (count c d) =>
    pack (multiplyAdd b p (A.submatrix (index ha q) id)
      (B.submatrix id (index hc s)) (C.submatrix (index ha q) (index hc s)))

def columns (g : Grid) := (g.map fun row => (row.map Prod.snd).sum).sum

def read (hd : 0 < d) (g : Grid) (i : Fin a) (j : Fin c) : ℕ :=
  (((g[(block hd i).val]!)[(block hd j).val]!).1[(lane hd i).val]!)[(lane hd j).val]!

private theorem sum_const (n k : ℕ) :
    (Array.ofFn fun _ : Fin n => k).sum = n*k := by
  have e : (Array.ofFn fun _ : Fin n => k) = Array.replicate n k := by
    ext <;> simp
  rw [e, Array.sum_replicate_nat]

variable [Fact p.Prime] (b : ℕ) (hp : p ≤ 2^b) (ha : 0 < a) (hc : 0 < c)
    (A : Matrix (Fin a) (Fin d) (ZMod p)) (B : Matrix (Fin d) (Fin c) (ZMod p))
    (C : Matrix (Fin a) (Fin c) (ZMod p))
include hp

private theorem panel (q : Fin (count a d)) (s : Fin (count c d)) :
    multiplyAdd b p ((words A).submatrix (index ha q) id)
      ((words B).submatrix id (index hc s)) ((words C).submatrix (index ha q) (index hc s)) =
      (words ((A*B+C).submatrix (index ha q) (index hc s)), d^3 * macCost b) := by
  rw [Matrix.submatrix_add, Pi.add_apply, Pi.add_apply, Matrix.submatrix_mul A B _ id _ Function.bijective_id]
  have h := multiplyAdd_spec b hp (A.submatrix (index ha q) id)
    (B.submatrix id (index hc s)) (C.submatrix (index ha q) (index hc s))
  rw [Fintype.card_fin, show d*(d*(d*macCost b)) = d^3 * macCost b by ring] at h
  exact h

omit hp in
private theorem fetch {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f)[i.val]! = f i := by
  rw [getElem!_pos _ _ (by simp)]
  simp

theorem read_run (hd : 0 < d) (i : Fin a) (j : Fin c) :
    read hd (run b p ha hc (words A) (words B) (words C)) i j =
      words (A*B+C) i j := by
  simp only [read, run, fetch, panel b hp ha hc A B C, pack]
  simp only [words, Matrix.map_apply, Matrix.submatrix_apply, index_block]

theorem columns_run :
    columns (run b p ha hc (words A) (words B) (words C)) =
      count a d * count c d * (d^3 * macCost b) := by
  simp only [columns, run, Array.map_ofFn, Function.comp_def, panel b hp ha hc A B C,
    pack, sum_const, Nat.mul_assoc]

theorem price_run (hd : 0 < d) :
    (columns (run b p ha hc (words A) (words B) (words C)) : ℝ) =
      TileController.price 3 (a,c,d) * macCost b := by
  rw [columns_run b hp ha hc A B C, count_eq a hd, count_eq c hd]
  simp [TileController.price, tiled, blocks, Nat.cast_mul, mul_assoc]


end GridProofs
open TileController

/-- Independent operands for one multiply-add at each split. -/
structure Job (p : ℕ) (z : ℕ × ℕ × ℕ) where
  left : Matrix (Fin z.1) (Fin z.2.2) (ZMod p)
  right : Matrix (Fin z.2.2) (Fin z.2.1) (ZMod p)
  acc : Matrix (Fin z.1) (Fin z.2.1) (ZMod p)

def Jobs (p : ℕ) : Plan → Type
  | .leaf => Unit
  | .split z l r => Job p z × Jobs p l × Jobs p r

variable {p : ℕ} [Fact p.Prime]

def execute (b : ℕ) {z : ℕ × ℕ × ℕ} (j : Job p z) : Grid :=
  if ha : 0 < z.1 then
    if hc : 0 < z.2.1 then
      run b p ha hc (words j.left) (words j.right) (words j.acc)
    else #[]
  else #[]

theorem execute_price (b : ℕ) (hp : p ≤ 2^b) (z : ℕ × ℕ × ℕ) (j : Job p z) :
    (columns (execute b j) : ℝ) = price 3 z * macCost b := by
  obtain ⟨a,c,d⟩ := z
  by_cases ha : 0 < a
  · by_cases hc : 0 < c
    · simp only [execute, dite_eq_left ha, dite_eq_left hc]
      by_cases hd : 0 < d
      · exact price_run b hp ha hc j.left j.right j.acc hd
      rw [columns_run b hp ha hc j.left j.right j.acc]
      simp [price, tiled, Nat.eq_zero_of_not_pos hd]
    simp [execute, columns, price, tiled, blocks, Nat.eq_zero_of_not_pos hc]
  simp [execute, columns, price, tiled, blocks, Nat.eq_zero_of_not_pos ha]

inductive Output where
  | leaf
  | split (g : Grid) (l r : Output)

def Output.cost : Output → ℕ
  | .leaf => 0
  | .split g l r => columns g + l.cost + r.cost

def eval (b : ℕ) : (t : Plan) → Jobs p t → Output
  | .leaf, _ => .leaf
  | .split _ l r, js => .split (execute b js.1) (eval b l js.2.1) (eval b r js.2.2)

theorem eval_price (b : ℕ) (hp : p ≤ 2^b) (t : Plan) (js : Jobs p t) :
    ((eval b t js).cost : ℝ) = t.cost 3 * macCost b := by
  induction t with
  | leaf => simp [eval, Output.cost, Plan.cost]
  | split z l r il ir =>
    simp only [eval, Output.cost, Nat.cast_add, execute_price b hp, il, ir, Plan.cost, add_mul]

theorem eval_compile_le {V : Type} (b : ℕ) (hp : p ≤ 2^b) (R k h : ℕ) (xs : List V)
    (hr : 1 ≤ R) (hk : 2 ≤ k) (js : Jobs p (compile R k h xs).1) :
    ((eval b (compile R k h xs).1 js).cost : ℝ) ≤
      4 * (h * (xs.length : ℝ) * (R : ℝ) ^ exponent k 3) * macCost b := by
  rw [eval_price b hp]
  exact mul_le_mul_of_nonneg_right (compile_cost_le R k h xs 3 hr hk (by norm_num))
    (by positivity)

/-- Readback at every split with positive inner dimension. -/
def Correct : (t : Plan) → Jobs p t → Output → Prop
  | .leaf, _, .leaf => True
  | .split z l r, js, .split g x y =>
    (∀ (hd : 0 < z.2.2) (i : Fin z.1) (j : Fin z.2.1),
      read hd g i j = words (js.1.left * js.1.right + js.1.acc) i j) ∧
    Correct l js.2.1 x ∧ Correct r js.2.2 y
  | _, _, _ => False

theorem eval_correct (b : ℕ) (hp : p ≤ 2^b) (t : Plan) (js : Jobs p t) :
    Correct t js (eval b t js) := by
  induction t with
  | leaf => trivial
  | split z l r il ir =>
    refine ⟨?_, il _, ir _⟩
    intro hd i j
    have ha := Nat.zero_lt_of_lt i.isLt
    have hc := Nat.zero_lt_of_lt j.isLt
    simp only [execute, dite_eq_left ha, dite_eq_left hc]
    exact read_run b hp ha hc _ _ _ hd i j

end DyadicRank.TileGrid
