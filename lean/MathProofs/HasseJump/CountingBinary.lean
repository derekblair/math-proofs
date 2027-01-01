import MathProofs.HasseJump.CountingOracleCost
import MathProofs.HasseJump.BitFolds
import MathProofs.HasseTreedepth.BuildWeftCliqueWide

/-! # Exact replies as binary lists

The oracle returns least significant digits first, with no padding.
The saved question and the list spine are part of the charged code.
The decoder is total even on inputs containing digits larger than one.
-/

namespace HasseJump.AnchorOrder.Batch
open HasseTreedepth Param

def unpack (xs : List ℕ) : ℕ :=
  ((List.range xs.length).map fun i => xs.getD i 0 * 2^i).sum

private theorem double (l : List ℕ) (f : ℕ → ℕ) :
    2 * (l.map f).sum = (l.map fun i => f i * 2).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add,ih,
      Nat.mul_comm 2 (f i)]

theorem unpack_cons (a : ℕ) (xs : List ℕ) :
    unpack (a :: xs) = a + 2 * unpack xs := by
  unfold unpack
  rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.sum_cons,
    List.getD_cons_zero,List.map_map,double]
  simp only [Function.comp_def,List.getD_cons_succ,pow_zero,mul_one,pow_succ,mul_assoc]

theorem unpack_digits (w a : ℕ) (h : a < 2^w) :
    unpack (digits w 2 a) = a := by
  induction w generalizing a with
  | zero =>
    rw [pow_zero] at h
    exact (show unpack (digits 0 2 a) = 0 from rfl).trans (by omega)
  | succ w ih =>
    rw [pow_succ] at h
    rw [digits_succ,unpack_cons,ih (a/2) (by omega)]
    exact Nat.mod_add_div _ _

theorem unpack_time {M : CostModel} : BitPT M unpack :=
  BitPT.sum (f := fun (xs : List ℕ) (i : ℕ) => xs.getD i 0 * 2^i)
    (PTS.range' (PTS.length' PTS.ident))
    ((BitPT.of_pts (PTS.getD' PTS.fst PTS.snd 0)).mul
      ((BitPT.of_pts (PTS.const 2)).pow PTS.snd))

abbrev Mail := List (Tagged × List ℕ)

noncomputable def bits (q : Tagged) :=
  (q,digits (countFour q.2).size 2 (countFour q.2))

def unbox (q : Tagged × List ℕ) := (q.1,unpack q.2)

theorem list_encoding (qs : List Tagged) :
    (qs.map bits).map unbox = qs.map answered := by
  rw [List.map_map]
  have h : unbox ∘ bits = answered := by
    funext q
    exact congrArg (fun a => (q,a)) (unpack_digits _ (countFour q.2) (Nat.size_le.mp le_rfl))
  rw [h]

theorem bits_spec (q : Tagged) :
    (bits q).2.length = (countFour q.2).size ∧
    ∀ i < (bits q).2.length, (bits q).2.getD i 0 < 2 := by
  dsimp only [bits]
  rw [digits_length]
  refine ⟨rfl,fun i hi => ?_⟩
  rw [digits_getD _ _ _ i hi]
  exact Nat.mod_lt _ (by decide)

theorem digit_size (w a : ℕ) : csize (digits w 2 a) ≤ 3*w+1 := by
  induction w generalizing a with
  | zero => exact le_refl _
  | succ w ih =>
    rw [digits_succ,csize_cons,csize_nat]
    have := ih (a/2)
    omega

theorem bits_size : SizePoly (List.map bits) := by
  have step : SizePoly bits := by
    refine ((PolyIn.self.add ((PolyIn.const 3).mul (PolyIn.self.mul PolyIn.self))).add
      (PolyIn.const 5)).mono fun q => ?_
    rw [bits,csize_prod]
    have h := digit_size (countFour q.2).size (countFour q.2)
    have le := (answer_bits q.2).trans (Nat.add_le_add_right
      (Nat.mul_le_mul (target_le q) (target_le q)) 1)
    omega
  have a : SizePoly fun z : Unit × Tagged => bits z.2 := SizePoly.snd.comp step
  exact ((SizePoly.const ()).pair SizePoly.ident).comp a.map

theorem unbox_time {M : CostModel} : PT M (List.map unbox) := by
  have step : PT M unbox := PT.fst.pair (unpack_time.pre PTS.snd).1
  have a : PT M fun z : Unit × Tagged × List ℕ => unbox z.2 :=
    PT.snd.comp step SizePoly.snd
  have prep : PTS M fun z : Mail => ((),z) := (PTS.const ()).pair PTS.ident
  exact prep.1.comp a.map prep.2

end HasseJump.AnchorOrder.Batch
