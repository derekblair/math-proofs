import MathProofs.HasseJump.BinaryCost
import MathProofs.HasseJump.PatternCost
import Mathlib.Data.Int.ModEq

/-! # Fixed-width arithmetic for signed counts

Only the final nonnegative count must fit. All intermediate equalities
are congruences, so a negative coefficient needs no separate sign bit.
The width is a natural input, the operands are lists of bits.
-/

namespace HasseJump.CountWord
open Binary (Word value)
open HasseTreedepth Param

abbrev Represents (k : ℕ) (w : Word) (z : ℤ) : Prop :=
  Int.ModEq ((2^k : ℕ) : ℤ) (value w) z

variable {k : ℕ} {x y : Word} {a b : ℤ}

theorem exact_value {n : ℕ} (h : Represents k x n) (short : x.length ≤ k)
    (small : n < 2^k) : value x = n := by
  have bound := Binary.low_lt x k
  rw [Binary.low,List.take_of_length_le short] at bound
  have eq : value x % 2^k = n % 2^k := Int.natCast_modEq_iff.mp h
  rwa [Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt small] at eq

private theorem pad (k : ℕ) (x : Word) : value (takeB k x) = Binary.low x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Binary.low_succ,← ih]
    simp only [takeB,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      Binary.value_append,List.length_map,List.length_range,Binary.value,mul_zero,add_zero]

theorem reduce (k : ℕ) (x : Word) : Represents k (takeB k x) (value x) := by
  unfold Represents
  rw [pad]
  by_cases h : x.length ≤ k
  · simp only [Binary.low,List.take_of_length_le h,Int.ModEq.refl]
  · have split := Binary.value_append (x.take k) (x.drop k)
    rw [List.take_append_drop,List.length_take,min_eq_left (le_of_not_ge h)] at split
    apply Int.modEq_iff_add_fac.mpr
    refine ⟨(value (x.drop k) : ℤ),?_⟩
    unfold Binary.low
    exact_mod_cast split

def plus (k : ℕ) (x y : Word) : Word := takeB k (Binary.add x y)

theorem plus_length (k : ℕ) (x y : Word) : (plus k x y).length = k := by
  simp only [plus,takeB,List.length_map,List.length_range]

theorem plus_spec (hx : Represents k x a) (hy : Represents k y b) :
    Represents k (plus k x y) (a+b) := by
  have h := reduce k (Binary.add x y)
  rw [Binary.value_add,Nat.cast_add] at h
  exact Int.ModEq.trans h (Int.ModEq.add hx hy)

def minusOne (k : ℕ) : Word := (List.range k).map fun _ => true

theorem minusOne_spec (k : ℕ) : Represents k (minusOne k) (-1) := by
  have h : value (minusOne k) + 1 = 2^k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ]
      simp only [minusOne,List.range_succ,List.map_append,List.map_cons,List.map_nil,
        Binary.value_append,List.length_map,List.length_range,Binary.value,Bool.toNat_true,
        mul_zero,add_zero,mul_one] at ih ⊢
      omega
  have e : (value (minusOne k) : ℤ) + 1 = ((2^k : ℕ) : ℤ) := by exact_mod_cast h
  apply Int.modEq_iff_add_fac.mpr
  exact ⟨-1,by rw [mul_neg_one]; omega⟩

/-- Scan the multiplier from the most significant end. -/
def digit (k : ℕ) (x acc : Word) (d : Bool) : Word :=
  plus k (false :: acc) (bif d then x else [])

def times (k : ℕ) (x y : Word) : Word := y.reverse.foldl (digit k x) []

theorem digit_bound (k : ℕ) (x ds : Word) :
    (ds.foldl (digit k x) []).length ≤ k := by
  induction ds using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton ds d _ =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,digit,plus_length,le_refl]

private theorem horner (k : ℕ) (x y : Word) :
    Represents k (times k x y) ((value x : ℤ) * value y) := by
  induction y with
  | nil => simp [Represents,times,Binary.value]
  | cons d y ih =>
    have dbl : Represents k (false :: times k x y) (2 * ((value x : ℤ) * value y)) := by
      simp only [Represents,Binary.value,Bool.toNat_false,zero_add,Nat.cast_mul,Nat.cast_ofNat]
      exact Int.ModEq.mul_left 2 ih
    have bit : Represents k (bif d then x else []) ((value x : ℤ) * d.toNat) := by
      cases d <;> simp [Represents,Binary.value]
    have e : (value x : ℤ) * value (d :: y) =
        2 * ((value x : ℤ) * value y) + (value x : ℤ) * d.toNat := by
      rw [Binary.value,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      ring
    rw [e,times,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact plus_spec dbl bit

theorem times_spec (hx : Represents k x a) (hy : Represents k y b) :
    Represents k (times k x y) (a*b) :=
  Int.ModEq.trans (horner k x y) (Int.ModEq.mul hx hy)

section Cost
variable {A : Type} [Code A] {M : CostModel} {K : A → ℕ} {X Y : A → Word}

theorem pts_plus (p : PTS M K) (u : PTS M X) (v : PTS M Y) :
    PTS M fun i => plus (K i) (X i) (Y i) :=
  pts_takeB p (Binary.pts_add u v)

theorem pts_minusOne (p : PTS M K) : PTS M fun i => minusOne (K i) :=
  PTS.map₂ (F := fun _ _ => true) (PTS.range' p) (PTS.const true)

private theorem pts_digit : PTS M fun q : (ℕ × Word) × Word × Bool =>
    digit q.1.1 q.1.2 q.2.1 q.2.2 := by
  have dbl : PTS M fun q : (ℕ × Word) × Word × Bool => false :: q.2.1 :=
    PTS.cons' (PTS.const false) PTS.snd.fst'
  have bit : PTS M fun q : (ℕ × Word) × Word × Bool => bif q.2.2 then q.1.2 else [] :=
    PTS.cond' PTS.snd.snd' PTS.fst.snd' (PTS.const ([] : Word))
  unfold digit
  exact pts_plus PTS.fst.fst' dbl bit

private theorem digit_size (k : ℕ) (x ds : Word) :
    csize (ds.foldl (digit k x) []) ≤ 3*k+1 :=
  (csize_bools (ds.foldl (digit k x) [])).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_left 3 (digit_bound k x ds)))

/-- Convert the tupled machine step to a curried fold before substituting
the arithmetic operation. The prefix obligation then has the same fold
under `csize` as the size lemma. -/
theorem pts_fold {γ β δ : Type} [Code γ] [Code β] [Code δ] (op : γ → β → δ → β)
    (step : PTS M fun q : γ × β × δ => op q.1 q.2.1 q.2.2)
    {E : A → γ} {I : A → β} {L : A → List δ} {S : A → ℕ}
    (env : PTS M E) (init : PTS M I) (items : PTS M L) (size : PolyIn S csize)
    (bound : ∀ i j, j ≤ (L i).length →
      csize (((L i).take j).foldl (op (E i)) (I i)) ≤ S i) :
    PTS M fun i => (L i).foldl (op (E i)) (I i) :=
  pts_foldl_gen step env init items size bound

/-- The second environment component is the multiplicand or the memory. -/
theorem pts_fold_pair {γ β δ : Type} [Code γ] [Code β] [Code δ]
    (op : ℕ → γ → β → δ → β)
    (step : PTS M fun q : (ℕ × γ) × β × δ => op q.1.1 q.1.2 q.2.1 q.2.2)
    {E : A → γ} {I : A → β} {L : A → List δ} {S : A → ℕ}
    (p : PTS M K) (u : PTS M E) (init : PTS M I) (items : PTS M L)
    (size : PolyIn S csize)
    (bound : ∀ i j, j ≤ (L i).length →
      csize (((L i).take j).foldl (op (K i) (E i)) (I i)) ≤ S i) :
    PTS M fun i => (L i).foldl (op (K i) (E i)) (I i) :=
  pts_fold (fun q : ℕ × γ => op q.1 q.2) step (p.pair u) init items size bound

theorem pts_times (p : PTS M K) (u : PTS M X) (v : PTS M Y) :
    PTS M fun i => times (K i) (X i) (Y i) := by
  have pk : PolyIn K csize := p.2.mono fun i => Nat.le_succ (K i)
  have size : PolyIn (fun i => 3*K i+1) csize :=
    ((PolyIn.const 3).mul pk).add (PolyIn.const 1)
  unfold times
  exact pts_fold_pair digit pts_digit p u (PTS.const ([] : Word)) (Frontier.pts_reverse v) size
    (fun i j _ => digit_size (K i) (X i) ((Y i).reverse.take j))

end Cost
end HasseJump.CountWord
