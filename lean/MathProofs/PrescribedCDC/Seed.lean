import MathProofs.PrescribedCDC.Stability

/-!
# All terminal comparisons involving a leaf

Every surviving mark must clear each cut in a fixed list. For rows in
this register, these necessary inequalities force either the leaf point
itself or at least 248 points. The numerical data below are only hints.
The kernel checks every block against them, including the final block.
-/

namespace MarkedTreeCut.FivePalette.Register
open Finset

def probes : List ℕ := [1,2,3,4,7,8]
def asMask (m : ℕ) : Mask := fun i => m.testBit i.val
def leafPoint (i : Marks) := projection (pointFlux i sA)

theorem probe_split : ∀ m ∈ probes, ∃ i j, asMask m i ≠ asMask m j := by
  decide +kernel

/-- One low bit per field. A cut threshold is three on the leaf's side,
and four otherwise. The three-bit costs require no validity premise. -/
def gate (n : ℕ) (i : Marks) (m : ℕ) : ℕ :=
  let s := asMask m
  let k := 256 + 3 * mask s
  let top := column n (k+2)
  if s i then top ||| (column n k &&& column n (k+1)) else top

def passes (n : ℕ) (i : Marks) : List ℕ → ℕ
  | [] => stripe 256
  | m :: ms => gate n i m &&& passes n i ms

def misses (n : ℕ) (i : Marks) : ℕ :=
  passes n i probes &&& (stripe 256 ^^^ column n (index (leafPoint i)))

/-- A common superset of the holes among the exceptional profiles. -/
def omitted (k : ℕ) : Bool := [0,1,3,8,32,34].contains k

def safe (n : ℕ) : Bool :=
  (List.finRange 5).all fun i =>
    let bad := misses n i
    bad == 0 || (List.range 256).all fun k =>
      omitted k || (bad &&& column n k) == bad

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem all_safe : data.all safe = true := by decide +kernel

theorem many_points : 248 ≤ (univ.filter fun p : Point => omitted (index p) = false).card := by
  decide +kernel

theorem threshold (v : ℕ) (b : Bool) (h : 4 ≤ (if b then 1 else 0) + v % 8) :
    (if b then v.testBit 2 || (v.testBit 0 && v.testBit 1) else v.testBit 2) = true := by
  have small : ∀ (c : Bool) (t : Fin 8), 4 ≤ (if c then 1 else 0) + t.val →
      (if c then t.val.testBit 2 || (t.val.testBit 0 && t.val.testBit 1)
       else t.val.testBit 2) = true := by decide
  have ok := small b ⟨v % 2^3,Nat.mod_lt _ (by decide)⟩ h
  simpa only [Nat.testBit_mod_two_pow,show decide (2 < 3) = true by decide,
    show decide (0 < 3) = true by decide,show decide (1 < 3) = true by decide,
    Bool.true_and] using ok

theorem gate_bit {j n : ℕ} (hj : j < 256) {i : Marks}
    (h : (Row.leaf i).CanGlue (unpack (n >>> (352*j)))) (m : ℕ) (hm : m ∈ probes) :
    (gate n i m).testBit (352*j) = true := by
  have ok := threshold ((n >>> (352*j)) >>> (256 + 3 * mask (asMask m))) (asMask m i)
    (h _ (probe_split m hm))
  simp only [gate]
  split <;> rename_i he
  · rw [ite_eq_left he] at ok
    simp only [Nat.testBit_or,Nat.testBit_and,column_at _ _ _ hj]
    simpa only [Nat.testBit_shiftRight,Nat.add_zero] using ok
  · rw [ite_eq_right he] at ok
    rw [column_at _ _ _ hj]
    simpa only [Nat.testBit_shiftRight] using ok

theorem passes_bit {j n : ℕ} (hj : j < 256) {i : Marks}
    (h : (Row.leaf i).CanGlue (unpack (n >>> (352*j))))
    (ms : List ℕ) (sub : ms ⊆ probes) : (passes n i ms).testBit (352*j) = true := by
  induction ms with
  | nil => exact stripe_bit hj
  | cons m ms ih =>
    rw [passes,Nat.testBit_and,gate_bit hj h m (sub (List.mem_cons_self ..)),
      ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))]
    rfl

theorem leaf_or_large {n j : ℕ} (hn : n ∈ data) (hj : j < 256) (i : Marks)
    (h : (Row.leaf i).CanGlue (unpack (n >>> (352*j)))) :
    leafPoint i ∈ (unpack (n >>> (352*j))).points ∨
      248 ≤ (unpack (n >>> (352*j))).points.card := by
  by_cases hit : (n >>> (352*j)).testBit (index (leafPoint i)) = true
  · exact .inl (mem_filter.mpr ⟨mem_univ _,hit⟩)
  right
  have bit : (misses n i).testBit (352*j) = true := by
    rw [misses,Nat.testBit_and,passes_bit hj h probes (by exact fun _ ha => ha),
      Nat.testBit_xor,stripe_bit hj,column_at _ _ _ hj,Bool.eq_false_iff.mpr hit]
    rfl
  have good := List.all_eq_true.mp (List.all_eq_true.mp all_safe n hn) i (List.mem_finRange i)
  apply Nat.le_trans many_points
  apply card_le_card
  intro p hp
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases Bool.or_eq_true_iff.mp good with none|some
  · have zero : misses n i = 0 := eq_of_beq none
    simp [zero] at bit
  have hp' := List.all_eq_true.mp some _ (List.mem_range.mpr (checkIndex p).1)
  have eq : (misses n i &&& column n (index p)) = misses n i := by
    simpa only [(mem_filter.mp hp).2,Bool.false_or,beq_iff_eq] using hp'
  have col := congrArg (fun w : ℕ => w.testBit (352*j)) eq
  simpa only [Nat.testBit_and,column_at _ _ _ hj,bit,Bool.true_and] using col

theorem leaf_pass (b : Row) (hb : b ∈ rest) (i : Marks) : (Row.leaf i).Pass b := by
  obtain ⟨n,hn,ha⟩ := List.mem_flatMap.mp hb
  obtain ⟨j,hj,rfl⟩ := mem_block ha
  intro glue
  rcases leaf_or_large hn hj i glue with hit|big
  · exact .inl ⟨leafPoint i,mem_singleton_self _,hit⟩
  · exact .inr (.inl (gap_of_sizes (by simp [Row.leaf]) big))

end MarkedTreeCut.FivePalette.Register
