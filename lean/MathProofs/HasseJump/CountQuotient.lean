import MathProofs.HasseJump.CountWord
import MathProofs.HasseJump.BinaryIndex

/-! # Exact division of a scaled binary count

Determine the quotient from its most significant bit down. At each bit
multiply the candidate by the divisor with enough room for the full product.
The scan takes one step per requested bit, including leading zeroes.
-/
namespace HasseJump.CountWord
open Binary (Word value)
open HasseTreedepth Param

private theorem word_lt (x : Word) : value x < 2^x.length := by
  have h := Binary.low_lt x x.length
  rwa [Binary.low,List.take_length] at h

private theorem full_product (x y : Word) :
    value (times (x.length + y.length) x y) = value x * value y := by
  let k := x.length + y.length
  have repr : Represents k (times k x y) ((value x * value y : ℕ) : ℤ) := by
    have same (w : Word) : Represents k w (value w) := by simp [Represents]
    rw [Nat.cast_mul]
    exact times_spec (same x) (same y)
  refine exact_value repr (digit_bound k x y.reverse) ?_
  change value x * value y < 2^(x.length + y.length)
  rw [pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right (value y) (word_lt x).le)
    (Nat.mul_lt_mul_of_pos_left (word_lt y) (Nat.pow_pos (by decide)))

private def trial (xs : Word) (i : ℕ) : Word :=
  ((List.range i).map fun _ => false) ++ (true :: xs)

private theorem trial_value (xs : Word) (i : ℕ) :
    value (trial xs i) = 2^(i+1) * value xs + 2^i := by
  have zeros : value ((List.range i).map fun _ => false) = 0 := by
    induction i with
    | zero => rfl
    | succ j ih =>
      rw [List.range_succ,List.map_append,Binary.value_append,ih]
      simp [Binary.value]
  rw [trial,Binary.value_append,zeros,List.length_map,List.length_range,
    Binary.value,Bool.toNat_true,pow_succ]
  ring

private def nextBit (d n xs : Word) (i : ℕ) : Bool :=
  let y := trial xs i
  BinaryIndex.leBits (times (d.length + y.length) d y) n

private def quotientStep (e : Word × Word) (xs : Word) (i : ℕ) : Word :=
  nextBit e.1 e.2 xs i :: xs

/-- The little-endian word for the quotient, with a prescribed output length. -/
def quotient (m : ℕ) (d n : Word) : Word :=
  (List.range m).reverse.foldl (quotientStep (d,n)) []

private theorem steps_length (e : Word × Word) (l : List ℕ) :
    (l.foldl (quotientStep e) []).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l i ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,quotientStep,List.length_cons,
      ih,List.length_append,List.length_singleton]

theorem quotient_length (m : ℕ) (d n : Word) : (quotient m d n).length = m := by
  rw [quotient,steps_length,List.length_reverse,List.length_range]

private theorem nextBit_iff {q : ℕ} {d n : Word} (pos : 0 < value d)
    (eq : value n = value d * q) (xs : Word) (i : ℕ) :
    nextBit d n xs i = true ↔ 2^(i+1) * value xs + 2^i ≤ q := by
  change BinaryIndex.leBits (times (d.length + (trial xs i).length) d (trial xs i)) n = true ↔ _
  rw [BinaryIndex.leBits_iff,full_product,eq,trial_value]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h pos,Nat.mul_le_mul_left _⟩

private theorem complete {q : ℕ} {d n : Word} (pos : 0 < value d)
    (eq : value n = value d * q) (m : ℕ) (xs : Word)
    (lo : 2^m * value xs ≤ q) (hi : q < 2^m * value xs + 2^m) :
    value ((List.range m).reverse.foldl (quotientStep (d,n)) xs) = q := by
  induction m generalizing xs with
  | zero =>
    simp only [pow_zero,one_mul] at lo hi
    change value xs = q
    omega
  | succ i ih =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.foldl_cons]
    change value ((List.range i).reverse.foldl (quotientStep (d,n))
      (nextBit d n xs i :: xs)) = q
    have shift (b : Bool) :
        2^i * value (b :: xs) = 2^(i+1) * value xs + 2^i * b.toNat := by
      rw [Binary.value,pow_succ]
      ring
    have split : (2 : ℕ)^(i+1) = 2^i + 2^i := by rw [pow_succ]; omega
    have test := nextBit_iff pos eq xs i
    cases bit : nextBit d n xs i with
    | false =>
      have skip : ¬ 2^(i+1) * value xs + 2^i ≤ q :=
        fun h => Bool.noConfusion (bit.symm.trans (test.mpr h))
      apply ih
      · rw [shift,Bool.toNat_false,mul_zero,add_zero]
        exact lo
      · rw [shift,Bool.toNat_false,mul_zero,add_zero]
        exact lt_of_not_ge skip
    | true =>
      apply ih
      · rw [shift,Bool.toNat_true,mul_one]
        exact test.mp bit
      · rw [shift,Bool.toNat_true,mul_one,Nat.add_assoc,← split]
        exact hi

theorem quotient_eq {m q : ℕ} {d n : Word} (pos : 0 < value d)
    (eq : value n = value d * q) (small : q < 2^m) :
    value (quotient m d n) = q := by
  refine complete pos eq m [] (by simp [Binary.value]) ?_
  rw [Binary.value,mul_zero,zero_add]
  exact small

private theorem pts_quotientStep {M : CostModel} :
    PTS M fun q : (Word × Word) × Word × ℕ => quotientStep q.1 q.2.1 q.2.2 := by
  have d : PTS M fun q : (Word × Word) × Word × ℕ => q.1.1 := PTS.fst.fst'
  have xs : PTS M fun q : (Word × Word) × Word × ℕ => q.2.1 := PTS.snd.fst'
  have padZeros : PTS M fun q : (Word × Word) × Word × ℕ =>
      (List.range q.2.2).map fun _ => false :=
    PTS.map₂ (F := fun _ _ => false) (PTS.range' PTS.snd.snd') (PTS.const false)
  have y := PTS.append' padZeros (PTS.cons' (PTS.const true) xs)
  have prod := pts_times ((PTS.length' d).add (PTS.length' y)) d y
  exact PTS.cons' ((prod.pair PTS.fst.snd').comp Binary.pts_scan).snd'.snd' xs

theorem pts_quotient {A : Type} [Code A] {M : CostModel} {m : A → ℕ} {d n : A → Word}
    (p : PTS M m) (a : PTS M d) (b : PTS M n) :
    PTS M fun i => quotient (m i) (d i) (n i) := by
  have pm : PolyIn m csize := p.2.mono fun i => Nat.le_succ (m i)
  unfold quotient
  refine pts_fold quotientStep pts_quotientStep (a.pair b) (PTS.const ([] : Word))
    (Frontier.pts_reverse (PTS.range' p)) (((PolyIn.const 3).mul pm).add (PolyIn.const 1)) ?_
  intro i j _
  refine (csize_bools _).trans ?_
  rw [steps_length,List.length_take,List.length_reverse,List.length_range]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left 3 (min_le_right _ _))

end HasseJump.CountWord
