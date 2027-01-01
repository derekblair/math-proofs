import MathProofs.HasseJump.CountWord
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Fixed-width sums and products of integral rational values

The rational specification can contain fractions, provided each operand of
the word computation has an integer witness. Only the final readout needs
an upper bound on the value represented.
-/
namespace HasseJump.CountWord
open Binary (Word)
open HasseTreedepth Param

def Lift (k : ℕ) (x : Word) (a : ℚ) : Prop :=
  ∃ z : ℤ, Represents k x z ∧ (z : ℚ) = a

theorem Lift.raw (k : ℕ) (x : Word) : Lift k x (Binary.value x) :=
  ⟨(Binary.value x : ℤ),by simp [Represents],by rw [Int.cast_natCast]⟩

theorem Lift.one (k : ℕ) : Lift k [true] 1 := by
  simpa [Binary.value] using Lift.raw k [true]

theorem Lift.add {k : ℕ} {x y : Word} {a b : ℚ} (hx : Lift k x a) (hy : Lift k y b) :
    Lift k (plus k x y) (a + b) := by
  obtain ⟨z,hz,ez⟩ := hx
  obtain ⟨w,hw,ew⟩ := hy
  exact ⟨z+w,plus_spec hz hw,by rw [Int.cast_add,ez,ew]⟩

theorem Lift.mul {k : ℕ} {x y : Word} {a b : ℚ} (hx : Lift k x a) (hy : Lift k y b) :
    Lift k (times k x y) (a * b) := by
  obtain ⟨z,hz,ez⟩ := hx
  obtain ⟨w,hw,ew⟩ := hy
  exact ⟨z*w,times_spec hz hw,by rw [Int.cast_mul,ez,ew]⟩

theorem Lift.neg {k : ℕ} {x : Word} {a : ℚ} (hx : Lift k x a) :
    Lift k (times k (minusOne k) x) (-a) := by
  have negOne : Lift k (minusOne k) (-1) := ⟨-1,minusOne_spec k,by simp⟩
  simpa only [neg_one_mul] using Lift.mul negOne hx

theorem Lift.exact_value {k : ℕ} {x : Word} {n : ℕ} (h : Lift k x n)
    (short : x.length ≤ k) (small : n < 2^k) : Binary.value x = n := by
  obtain ⟨z,hz,e⟩ := h
  have eq : z = (n : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_natCast,e]
  rw [eq] at hz
  exact CountWord.exact_value hz short small

def total (k l : ℕ) (f : ℕ → Word) : Word :=
  ((List.range l).map f).foldl (plus k) []

def product (k l : ℕ) (f : ℕ → Word) : Word :=
  ((List.range l).map f).foldl (times k) (takeB k [true])

theorem Lift.total {k l : ℕ} {f : ℕ → Word} {g : ℕ → ℚ}
    (h : ∀ i ∈ Finset.range l, Lift k (f i) (g i)) :
    Lift k (CountWord.total k l f) (∑ i ∈ Finset.range l, g i) := by
  induction l with
  | zero =>
    rw [show (∑ i ∈ Finset.range 0, g i) = 0 by simp]
    change Lift k [] 0
    simpa [Binary.value] using Lift.raw k []
  | succ l ih =>
    have prev := ih fun i hi =>
      h i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    rw [CountWord.total,List.range_succ,List.map_append,List.map_singleton,
      List.foldl_append,List.foldl_cons,List.foldl_nil,Finset.sum_range_succ]
    exact Lift.add prev (h l (Finset.mem_range.mpr (Nat.lt_succ_self l)))

theorem Lift.product {k l : ℕ} {f : ℕ → Word} {g : ℕ → ℚ}
    (h : ∀ i ∈ Finset.range l, Lift k (f i) (g i)) :
    Lift k (CountWord.product k l f) (∏ i ∈ Finset.range l, g i) := by
  induction l with
  | zero =>
    rw [show (∏ i ∈ Finset.range 0, g i) = 1 by simp]
    change Lift k (takeB k [true]) 1
    exact ⟨(Binary.value [true] : ℤ),CountWord.reduce k [true],by simp [Binary.value]⟩
  | succ l ih =>
    have prev := ih fun i hi =>
      h i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    rw [CountWord.product,List.range_succ,List.map_append,List.map_singleton,
      List.foldl_append,List.foldl_cons,List.foldl_nil,Finset.prod_range_succ]
    exact Lift.mul prev (h l (Finset.mem_range.mpr (Nat.lt_succ_self l)))

private theorem fold_length {k : ℕ} {op : Word → Word → Word}
    (bound : ∀ x y, (op x y).length ≤ k) {z : Word} (init : z.length ≤ k) (l : List Word) :
    (l.foldl op z).length ≤ k := by
  induction l using List.reverseRecOn with
  | nil => exact init
  | append_singleton l x _ =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact bound _ _

theorem total_length (k l : ℕ) (f : ℕ → Word) : (total k l f).length ≤ k :=
  fold_length (op := plus k) (z := []) (fun x y => (plus_length k x y).le)
    (Nat.zero_le k) ((List.range l).map f)

theorem product_length (k l : ℕ) (f : ℕ → Word) : (product k l f).length ≤ k :=
  fold_length (op := times k) (z := takeB k [true])
    (fun x y => digit_bound k x y.reverse) (by simp [takeB]) ((List.range l).map f)

section Cost
variable {M : CostModel} {A : Type} [Code A] {K L : A → ℕ} {F : A → ℕ → Word}

private theorem pts_fold_range (op : ℕ → Word → Word → Word)
    (step : PTS M fun a : ℕ × Word × Word => op a.1 a.2.1 a.2.2)
    (bound : ∀ k x y, (op k x y).length ≤ k)
    {Z : A → Word} (init : PTS M Z) (short : ∀ i, (Z i).length ≤ K i)
    (p : PTS M K) (q : PTS M L) (f : PTS M fun a : A × ℕ => F a.1 a.2) :
    PTS M fun i => ((List.range (L i)).map (F i)).foldl (op (K i)) (Z i) := by
  have pk : PolyIn K csize := p.2.mono fun i => Nat.le_succ (K i)
  refine pts_fold op step p init (PTS.map₂ (F := F) (PTS.range' q) f)
    (((PolyIn.const 3).mul pk).add (PolyIn.const 1)) ?_
  intro i j _
  have len := fold_length (op := op (K i)) (z := Z i) (bound (K i)) (short i)
    (((List.range (L i)).map (F i)).take j)
  exact (csize_bools _).trans (Nat.succ_le_succ (Nat.mul_le_mul_left 3 len))

theorem pts_total (p : PTS M K) (q : PTS M L) (f : PTS M fun a : A × ℕ => F a.1 a.2) :
    PTS M fun i => total (K i) (L i) (F i) :=
  pts_fold_range (F := F) (K := K) (L := L) plus (pts_plus PTS.fst PTS.snd.fst' PTS.snd.snd')
    (fun k x y => (plus_length k x y).le) (PTS.const ([] : Word))
    (fun _ => Nat.zero_le _) p q f

theorem pts_product (p : PTS M K) (q : PTS M L) (f : PTS M fun a : A × ℕ => F a.1 a.2) :
    PTS M fun i => product (K i) (L i) (F i) :=
  pts_fold_range (F := F) (K := K) (L := L) times (pts_times PTS.fst PTS.snd.fst' PTS.snd.snd')
    (fun k x y => digit_bound k x y.reverse) (pts_takeB p (PTS.const [true]))
    (fun _ => by simp [takeB]) p q f

end Cost
end HasseJump.CountWord
