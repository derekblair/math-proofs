import MathProofs.HasseJump.CountingPairBound
import MathProofs.HasseJump.CountingNormalize

/-! # Computing the number of relevant positions

Only the factorial leaf needs the bit cost convention. The caller
computes its exact bit length and then uses unary indices as usual.
-/

namespace HasseJump.CountingPosition.Paired
open HasseTreedepth Param CountingEncode Flat
open AnchorOrder (Four fours countFour)

def span (n : ℕ) := n.factorial.size

theorem span_le (n : ℕ) : span n ≤ n.size * n + 1 := by
  have a : n ^ n ≤ (2 ^ n.size) ^ n :=
    Nat.pow_le_pow_left (Nat.size_le.mp le_rfl).le _
  rw [← pow_mul] at a
  exact Nat.size_le.mpr (((Nat.factorial_le_pow n).trans a).trans_lt
    (Nat.pow_lt_pow_succ (by decide)))

theorem span_square (n : ℕ) : span n ≤ n * n + 1 :=
  (span_le n).trans (Nat.succ_le_succ
    (Nat.mul_le_mul_right n (Nat.size_le.mpr Nat.lt_two_pow_self)))

variable {M : CostModel}

theorem pts_span : PTS M span := by
  let cap := fun n : ℕ => n*n+1
  let pair := fun n : ℕ => (n.factorial,cap n)
  have a : BitPT M Nat.factorial := BitPT.factorial PTS.ident
  have b : PTS M cap := (PTS.ident.mul PTS.ident).add (PTS.const 1)
  have small : PolyIn (fun n => budget (pair n)) csize :=
    a.2.add (b.2.mono fun n => Nat.le_succ (cap n))
  obtain ⟨_,make,pm⟩ := a.1.pair b.1
  obtain ⟨_,emit,pe⟩ := (write_time (M := M)).1
  have bits : PTS M fun n => write (pair n) :=
    ⟨⟨_,M.comp make emit,pm.add (PolyIn.comp (f := pair) pe small)⟩,
      PolyIn.comp (f := pair) (write_time (M := M)).2 small⟩
  refine bits.length'.of_eq fun n => ?_
  change n.factorial.size = (write (n.factorial,n*n+1)).length
  rw [write_eq n.factorial (n*n+1) (span_square n),digits_length]

abbrev Question := Four × ℕ

def relevant (q : Question) : Bool := decide (q.2 < span (fours.size q.1 / 2))

theorem pts_relevant : PTS M relevant := by
  have raw : PTS M fun q : Question => q.1.val.val := PTS.fst.recode fun _ => rfl
  have n : PTS M fun q : Question => fours.size q.1 :=
    (raw.fst'.comp pts_posetCode).comp pts_N
  exact PTS.lt' PTS.snd ((n.div (PTS.const 2)).comp pts_span)

theorem irrelevant (q : Question) (h : relevant q ≠ true) : target.answer q = false := by
  have le : span (fours.size q.1 / 2) ≤ q.2 :=
    le_of_not_gt fun lt => h (decide_eq_true lt)
  have bits : countFour q.1 < 2^span (fours.size q.1 / 2) :=
    Nat.size_le.mp (Nat.size_le_size (count_bound q.1))
  apply Bool.eq_false_iff.mpr
  refine mt (target.answer_eq_true q).mp ?_
  change ¬ digit 2 (countFour q.1) q.2 = 1
  rw [digit_eq_zero_of_ge bits le]
  decide

theorem relevant_limit (q : Question) (h : relevant q = true) : q.2 < limit q.1 := by
  have le := Nat.div_le_self (fours.size q.1) 2
  have lt : q.2 < span (fours.size q.1 / 2) := of_decide_eq_true h
  exact lt.trans_le ((span_square _).trans (Nat.succ_le_succ (Nat.mul_le_mul le le)))

end HasseJump.CountingPosition.Paired
