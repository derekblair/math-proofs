import MathProofs.PrescribedCDC.LeafGroups

/-!
# Every active output reference names a genuine catalogue row

The marker at the high end of each block certifies the length of
that block. Packing relocates a field but preserves each of its bits.
-/

namespace MarkedTreeCut.FivePalette.Register.Packed
open Finset

def height (b : ℕ) := if b = 0 then 56 else 256

theorem heights : ∀ b : Fin 209,
    (data.getD b.val 0) >>> (352 * height b.val) = 1 := by decide +kernel

theorem block_contains (k n j m : ℕ) (hn : n >>> (352*k) = 1) (hj : j < k)
    (hm : k ≤ m) : unpack (n >>> (352*j)) ∈ block m n := by
  induction k generalizing n j m with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [show 352*(k+1) = 352+352*k by omega,Nat.shiftRight_add] at hn
      have nz : n ≠ 1 := by
        rintro rfl
        rw [show (1:ℕ) >>> 352 = 0 by decide,Nat.zero_shiftRight] at hn
        contradiction
      rw [block,ite_eq_right nz]
      cases j with
      | zero => simp
      | succ j =>
        rw [show 352*(j+1)=352+352*j by omega,Nat.shiftRight_add]
        exact List.mem_cons_of_mem _ (ih _ j m hn (by omega) (by omega))

set_option exponentiation.threshold 60000 in
theorem live_range {q : ℕ} (h : active.testBit q = true) :
    q/256 < 209 ∧ q%256 < height (q/256) := by
  have sub : active &&& frame = active := by decide +kernel
  have eq := congrArg (fun t : ℕ => t.testBit q) sub
  have hf : frame.testBit q = true := by
    simpa only [Nat.testBit_and,h,Bool.true_and] using eq
  have bound : q < 53504 := by
    simpa only [frame,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using hf
  refine ⟨by omega,?_⟩
  rw [active,Nat.testBit_xor,hf,Nat.testBit_shiftLeft,Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one] at h
  unfold height
  split
  · by_contra! hq
    rw [decide_eq_true (by omega : q ≥ 56),decide_eq_true (by omega : q-56 < 200)] at h
    contradiction
  · omega

theorem entry_get {q : ℕ} (h : active.testBit q = true) :
    data[q/256]? = some (data.getD (q/256) 0) := by
  have bound : q/256 < data.length := by rw [data_size]; exact (live_range h).1
  simp [List.getD,bound]

theorem raw_slot {q : ℕ} (h : active.testBit q = true) {i : ℕ} (hi : i < 352) :
    (raw i).testBit q = (data.getD (q/256) 0 >>> (352*(q%256))).testBit i := by
  rw [raw_eq _ hi]
  simpa only [Nat.div_add_mod] using collect_bit (entry_get h) (Nat.mod_lt q (by decide : 0 < 256)) i

set_option exponentiation.threshold 60000 in
theorem exists_field {q : ℕ} (h : active.testBit q = true) : ∃ a ∈ rest, Field a q := by
  obtain ⟨bound,hj⟩ := live_range h
  let n := data.getD (q/256) 0
  let a := unpack (n >>> (352*(q%256)))
  have mem : a ∈ rest := by
    apply List.mem_flatMap.mpr
    exact ⟨n,List.mem_iff_getElem?.mpr ⟨_,entry_get h⟩,
      block_contains (height (q/256)) _ _ _ (heights ⟨q/256,bound⟩) hj
        (by unfold height; split <;> omega)⟩
  have hf : frame.testBit q = true := by
    rw [frame,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  refine ⟨a,mem,h,hf,?_,fun _ => Nat.mod_lt _ (by decide),?_⟩
  · unfold profile a unpack
    ext p
    simp only [mem_filter,raw_slot h (Nat.lt_trans (checkIndex p).1 (by decide : 256 < 352))]
    rfl
  · intro s k hk
    have := mask_bound s
    rw [raw_slot h (by omega)]
    change _ = (((n >>> (352*(q%256))) >>> (256+3*mask s)) % 2^3).testBit k
    rw [Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and,Nat.testBit_shiftRight
      (x := n >>> (352*(q%256)))]

theorem pack_at (f : ℕ → ℕ) {xs : List ℕ} {j x i : ℕ} (h : xs[j]? = some x)
    (hx : active.testBit (f x) = true) (hi : i < 352) :
    (pack f xs >>> (352*j)).testBit i = (raw i).testBit (f x) := by
  induction xs generalizing j with
  | nil => simp at h
  | cons y ys ih =>
    change (((_ % 2^352) ||| (pack f ys <<< 352)) >>> (352*j)).testBit i = _
    rw [Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    cases j with
    | zero =>
      simp at h
      subst y
      simp only [Nat.mul_zero,Nat.zero_add,decide_eq_true hi,Bool.true_and,
        decide_eq_false (Nat.not_le.mpr hi),Bool.false_and,Bool.or_false,raw_slot hx hi]
    | succ j =>
      have ge : 352*j.succ+i ≥ 352 := by omega
      rw [decide_eq_false (Nat.not_lt.mpr ge),decide_eq_true ge,
        show 352*j.succ+i-352=352*j+i by omega,← Nat.testBit_shiftRight (x := pack f ys),
        ih (by simpa using h)]
      simp

theorem col_point {a : Row} {xs : List ℕ} {j x : ℕ} {f : ℕ → ℕ}
    (h : xs[j]? = some x) (hj : j < 256) (ha : Field a (f x)) (p : Point) :
    (column (pack f xs) (index p)).testBit (352*j) = true ↔ p ∈ a.points := by
  rw [ha.points,column_at _ _ _ hj,pack_at _ h ha.present (by have := (checkIndex p).1; omega)]
  simp only [profile,mem_filter,mem_univ,true_and]

end MarkedTreeCut.FivePalette.Register.Packed
