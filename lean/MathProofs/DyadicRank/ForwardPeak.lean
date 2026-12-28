import MathProofs.DyadicRank.PackedStore
import MathProofs.DyadicRank.LinkedSpace

/-! Measure one plus the longest surviving image list. Zero means
no job, while one is a live job with no images at zero arity. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Forward
open Route (Input)
open Cache.Slots.Deferred (cursorWidth)
open Packed (high contents contents_eq imageCount vertex_fit)
open Template (program slope)
variable {n p : ℕ} {N : Input n} {js : List (Job n)}

def width (n : ℕ) := cursorWidth (n+1)

def expandPeak (fixed stride k : ℕ) :=
  if k = 0 then 0 else fixed+stride*(k-1)+1

private theorem expand_mono (fixed stride : ℕ) {a b : ℕ} (h : a ≤ b) :
    expandPeak fixed stride a ≤ expandPeak fixed stride b := by
  by_cases ha : a = 0
  · rw [expandPeak,ite_eq_left ha]
    exact Nat.zero_le _
  have hb : b ≠ 0 := by omega
  simp only [expandPeak,ite_eq_right ha,ite_eq_right hb]
  exact Nat.succ_le_succ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h 1)) _)

private theorem expand_max (fixed stride a b : ℕ) :
    expandPeak fixed stride (max a b) =
      max (expandPeak fixed stride a) (expandPeak fixed stride b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (expand_mono fixed stride h)]
  · rw [max_eq_left h,max_eq_left (expand_mono fixed stride h)]

theorem high_eq (fixed stride : ℕ) (xs : List (Job n)) :
    high fixed stride xs = expandPeak fixed stride (high 0 1 xs) := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [high,zero_add,one_mul,expand_max,ih]
    simp [expandPeak]

theorem high_zero (xs : List (Job n)) : high 0 1 xs = 0 ↔ xs = [] := by
  cases xs with
  | nil => simp [high]
  | cons j xs =>
    rw [high]
    have h := le_max_left (0+1*j.2.length+1) (high 0 1 xs)
    simp only [List.cons_ne_nil,iff_false]
    omega

private theorem high_bounds (xs : List (Job n)) (hd : ∀ j ∈ xs, j.2.Nodup) :
    high 0 1 xs ≤ n+1 ∧ high 0 1 xs ≤ (contents xs).length+1 := by
  induction xs with
  | nil => simp [high]
  | cons j xs ih =>
    obtain ⟨hn,hu⟩ := ih (fun i hi => hd i (List.mem_cons_of_mem _ hi))
    have hj := Linked.ids_le (hd j List.mem_cons_self)
    rw [high,contents,List.length_append,zero_add,one_mul]
    omega

theorem high_bound (h : Covers N p js) :
    high 0 1 js ≤ min n (imageCount N p) + 1 := by
  obtain ⟨hn,hu⟩ := high_bounds js (fun j hj => (h.data j hj).1)
  rw [contents_eq h] at hu
  omega

theorem high_fit (h : Covers N p js) : high 0 1 js < 2^width n :=
  (high_bound h).trans_lt ((Nat.succ_le_succ (min_le_left _ _)).trans_lt (vertex_fit (n+1)))

theorem depth_eq (h : Covers N p js) {d : ℕ} (hd : high 0 1 js = d+1) :
    (program p).length+slope (program p)*d+1 = programDepth N p := by
  have he := (Packed.high_program p js).trans h.depth
  rw [high_eq,hd] at he
  simpa only [expandPeak,ite_eq_right (show d+1 ≠ 0 by omega),Nat.add_sub_cancel] using he

end DyadicRank.Sieve.Pinned.Discovery.Forward
