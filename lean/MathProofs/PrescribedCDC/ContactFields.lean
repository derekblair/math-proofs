import MathProofs.PrescribedCDC.ContactCheck

/-!
# Relating a column bit to its register entry

Positions in a column are numbered 256b + j, where b is the block
number and j is the field number inside it. We prove that every entry
has a live position, including entries in the short initial block.
-/

namespace MarkedTreeCut.FivePalette.Register.Packed
open Finset

theorem source_bit (x j shift m : ℕ) :
    (takeBit x shift m).testBit j = x.testBit (if m.testBit j then j+shift else j) := by
  rw [takeBit,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
    Nat.add_comm shift]
  cases hm : m.testBit j <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    cases x.testBit j <;> cases x.testBit (j+shift) <;> rfl

theorem gather_bit (ps : List (ℕ × ℕ)) (x j : ℕ) :
    (gather ps x).testBit j = x.testBit (origin ps j) := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    change (gather ps (takeBit x p.1 p.2)).testBit j = _
    rw [ih,source_bit]
    rfl

theorem collect_bit {xs : List ℕ} {b j n : ℕ} (hb : xs[b]? = some n) (hj : j < 256)
    (i : ℕ) : (collect i xs).testBit (256*b+j) = (n >>> (352*j)).testBit i := by
  induction xs generalizing b with
  | nil => simp at hb
  | cons x xs ih =>
    change ((gather steps (x >>> i)) % (2^256) ||| (collect i xs <<< 256)).testBit _ = _
    rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    cases b with
    | zero =>
      simp at hb
      subst x
      simp only [Nat.mul_zero,Nat.zero_add,decide_eq_true hj,Bool.true_and,
        decide_eq_false (Nat.not_le.mpr hj),Bool.false_and,Bool.or_false]
      rw [gather_bit,show origin steps j = 352*j from placement ⟨j,hj⟩,
        Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.add_comm i]
    | succ b =>
      have h : 256*b.succ+j ≥ 256 := by omega
      rw [decide_eq_false (Nat.not_lt.mpr h),decide_eq_true h,
        show 256*b.succ+j-256=256*b+j by omega,ih (by simpa using hb)]
      simp

theorem raw_eq (i : ℕ) (hi : i < 352) : raw i = collect i data := by
  have h := List.all_eq_true.mp (cols_valid ⟨i/16,by omega⟩) (i%16)
    (List.mem_range.mpr (by omega))
  change (raw (16*(i/16)+i%16) == collect (16*(i/16)+i%16) data) = true at h
  rw [Nat.div_add_mod] at h
  exact eq_of_beq h

theorem truncate_block (m k n : ℕ) (h : n >>> (352*k) = 1) :
    block (k+m) n = block k n := by
  induction k generalizing n with
  | zero =>
    simp at h
    subst n
    cases m <;> simp [block]
  | succ k ih =>
    rw [Nat.succ_add,block,block]
    split
    · rfl
    · rw [ih (n >>> 352) (by rwa [← Nat.shiftRight_add,show 352+352*k=352*(k+1) by omega])]

theorem data_size : data.length = 209 := by decide +kernel
theorem short_head : data[0]?.map (fun n => n >>> (352*56)) = some 1 := by decide +kernel

set_option exponentiation.threshold 60000 in
theorem live {j b : ℕ} (hj : j < 256) (hb : b < 209) (first : b = 0 → j < 56) :
    active.testBit (256*b+j) = true ∧ frame.testBit (256*b+j) = true := by
  have outside : 256*b+j < 53504 := by omega
  have ht : frame.testBit (256*b+j) = true := by
    rw [frame,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true outside]
  refine ⟨?_,ht⟩
  rw [active,Nat.testBit_xor,ht,Nat.testBit_shiftLeft,Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one]
  by_cases h : b = 0
  · rw [decide_eq_false (by omega : ¬256*b+j ≥ 56)]
    rfl
  · rw [decide_eq_false (by omega : ¬256*b+j-56 < 200)]
    simp

noncomputable def profile (q : ℕ) : Finset Point :=
  univ.filter fun p => (raw (index p)).testBit q

structure Field (a : Row) (q : ℕ) : Prop where
  present : active.testBit q = true
  bounded : frame.testBit q = true
  points : a.points = profile q
  cost : ∀ s, a.cap s < 8
  digit : ∀ s k, k < 3 → (raw (256+3*mask s+k)).testBit q = (a.cap s).testBit k

theorem mask_bound : ∀ s : Mask, mask s < 32 := by decide +kernel

theorem field_of_mem {a : Row} (ha : a ∈ rest) : ∃ q, Field a q := by
  obtain ⟨n,hn,h⟩ := List.mem_flatMap.mp ha
  obtain ⟨b,hb⟩ := List.mem_iff_getElem?.mp hn
  have bound : b < 209 := by rw [← data_size]; exact (List.getElem?_eq_some_iff.mp hb).choose
  have use : ∃ j < 256, (b = 0 → j < 56) ∧ a = unpack (n >>> (352*j)) := by
    by_cases hz : b = 0
    · subst b
      have high := short_head
      rw [hb,Option.map_some,Option.some.injEq] at high
      change n >>> (352*56) = 1 at high
      rw [show 256 = 56 + 200 by rfl,truncate_block _ _ _ high] at h
      obtain ⟨j,hj,eq⟩ := mem_block h
      exact ⟨j,by omega,fun _ => hj,eq⟩
    · obtain ⟨j,hj,eq⟩ := mem_block h
      exact ⟨j,hj,fun e => (hz e).elim,eq⟩
  obtain ⟨j,hj,hf,rfl⟩ := use
  obtain ⟨h₁,h₂⟩ := live hj bound hf
  refine ⟨256*b+j,h₁,h₂,?_,fun _ => Nat.mod_lt _ (by decide),?_⟩
  · unfold profile unpack
    ext p
    simp only [mem_filter,raw_eq _ (Nat.lt_trans (checkIndex p).1 (by decide : 256 < 352)),
      collect_bit hb hj]
  · intro s k hk
    have := mask_bound s
    rw [raw_eq _ (by omega),collect_bit hb hj]
    change _ = (((n >>> (352*j)) >>> (256+3*mask s)) % 2^3).testBit k
    rw [Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and,Nat.testBit_shiftRight
      (x := n >>> (352*j))]

end MarkedTreeCut.FivePalette.Register.Packed
