import HasseAffinePass

/-! Count the expanded words without enumerating rows or columns.
The slow branch makes the formula total even for an arbitrary tile
with a negative endpoint. Such lengths are clipped by Span.size. -/
namespace HasseCounting.Stack.Replay.Batch

def area (a : Span) (n : ℕ) : ℕ :=
  if 0 ≤ a.base ∧ 0 ≤ a.val n then
    (n+1)*(a.size 0 + a.size n)/2
  else ((List.range (n+1)).map a.size).sum

private theorem twice (a : Span) (n : ℕ) (h : 0 ≤ a.base) (last : 0 ≤ a.val n) :
    2 * ((List.range (n+1)).map a.size).sum = (n+1)*(a.size 0 + a.size n) := by
  have low (k : ℕ) (le : k ≤ n) : 0 ≤ a.val k := by
    have := a.bounds le
    omega
  have asInt (k : ℕ) (le : k ≤ n) : (a.size k : ℤ) = a.val k :=
    Int.toNat_of_nonneg (low k le)
  have partialSum (k : ℕ) (le : k ≤ n) :
      2 * (((List.range (k+1)).map a.size).sum : ℤ) =
        ((k : ℤ)+1)*(a.val 0 + a.val k) := by
    induction k with
    | zero =>
      rw [List.range_succ, List.range_zero, List.nil_append, List.map_singleton,
        List.sum_singleton, asInt 0 (Nat.zero_le _), two_mul, Nat.cast_zero, zero_add, one_mul]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Nat.cast_add, asInt (k+1) le, mul_add, ih (by omega)]
      unfold Span.val
      push_cast
      ring
  have eq := partialSum n le_rfl
  rw [← asInt 0 (Nat.zero_le _), ← asInt n le_rfl] at eq
  exact_mod_cast eq

theorem area_eq (a : Span) (n : ℕ) :
    area a n = ((List.range (n+1)).map a.size).sum := by
  unfold area
  split
  · rename_i h
    rw [← twice a n h.1 h.2]
    omega
  · rfl

def Tile.ticks (x : Tile) : ℕ :=
  match x.count with
  | 0 => 0
  | n+1 => (x.runs.map fun b => area b.1 n).sum

private theorem split_sum (xs : List ℕ) (f g : ℕ → ℕ) :
    (xs.map fun i => f i + g i).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem flat_length (xs : List ℕ) (f : ℕ → List ℕ) :
    (xs.flatMap f).length = (xs.map fun i => (f i).length).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons]

theorem Tile.length (x : Tile) : x.expand.length = x.ticks := by
  obtain ⟨bs, _ | n⟩ := x
  · rfl
  change ((List.range (n+1)).flatMap fun i => Batch.expand i bs).length =
    (bs.map fun b => area b.1 n).sum
  rw [flat_length]
  induction bs with
  | nil => simp only [Batch.expand,List.flatMap_nil,List.length_nil,List.map_nil,List.sum_nil,
      List.map_const',List.sum_replicate,smul_eq_mul,Nat.mul_zero]
  | cons b bs ih =>
    have cons (i : ℕ) : (Batch.expand i (b :: bs)).length =
        b.1.size i + (Batch.expand i bs).length := by
      simp only [Batch.expand,List.flatMap_cons,List.length_append,List.length_replicate]
    simp only [cons,List.map_cons,List.sum_cons]
    rw [split_sum _ b.1.size (fun i => (Batch.expand i bs).length), ih, area_eq]

def charge (n : ℕ) (t : Tile) := n + t.ticks

theorem charge_eq (xs : List Tile) (n : ℕ) :
    xs.foldl charge n = n + (xs.flatMap Tile.expand).length := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.flatMap_cons,List.length_append,Tile.length,charge,Nat.add_assoc]

end HasseCounting.Stack.Replay.Batch
