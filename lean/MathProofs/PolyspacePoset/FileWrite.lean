import MathProofs.PolyspacePoset.FileSearch

/-! Write files with fixed-width headers, computed word fields and
a zero suffix. The source computations see the unchanged caller
prefix. No previously written record is used as scratch. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {α : Type} {n a i t w k : ℕ} {m : Memory} {enc : α → List Bool}
  {f : α → Segment} {g : α → Line n} {xs : List α}

def padded (n w k : ℕ) (enc : α → List Bool) (ys : File n α) :=
  payload enc ys ++ List.replicate ((k+1)*stride n w - ys.length*stride n w) false

theorem Holds.front {xs ys : List Bool} (h : Holds m i (xs++ys)) : Holds m i xs :=
  (split_holds h).1

theorem Holds.tape {ys : File n α} (h : Holds m i (padded n w k enc ys)) (c : ys.length ≤ k) :
    Holds m i (payload enc ys ++ [false]) := by
  have ht := Nat.mul_le_mul_right (stride n w) c
  have p : 0 < stride n w := by unfold stride; omega
  have q : 0 < (k+1)*stride n w - ys.length*stride n w := by rw [Nat.succ_mul k]; omega
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
  rw [padded,e,List.replicate_succ] at h
  exact Holds.front (ys := List.replicate d false) (by rw [List.append_assoc]; exact h)

def writeRows (n w : ℕ) (enc : α → List Bool) (f : α → Segment) : List α → Segment
  | [] => writeBits []
  | i::ys =>
    cat (stride n w) (cat (w+1) (writeBits (true :: enc i)) (f i)) (writeRows n w enc f ys)

def rowsFee (w t l : ℕ) := 1+l*(w+2+t)

theorem collect_size (xs : List α) (f : α → Line n) :
    (collect xs f).out.length = xs.length := by simp [collect]

theorem rows_written (len : ∀ j ∈ xs, (enc j).length = w)
    (h : ∀ j ∈ xs, Gives m a (f j) (g j).out t) :
    Builds m a (writeRows n w enc f xs) (payload enc (collect xs g).out) (rowsFee w t xs.length) := by
  induction xs with
  | nil => exact (written []).more (by simp [rowsFee])
  | cons x xs ih =>
    have l := len x List.mem_cons_self
    have u := written (m := m) (a := a) (true :: enc x)
    rw [List.length_cons,l] at u
    have z := u.cat (h x List.mem_cons_self) (k := w+1) (by rw [List.length_cons,l])
    have v := ih (fun j hj => len j (List.mem_cons_of_mem _ hj))
      (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have r := z.cat v (k := stride n w) (by
      rw [List.length_append,List.length_cons,l,bits_length]; unfold stride; omega)
    exact r.more (by unfold rowsFee; rw [List.length_cons,Nat.succ_mul xs.length]; omega)

def fileCode (n w k : ℕ) (enc : α → List Bool) (f : α → Segment) (xs : List α) :=
  cat (xs.length*stride n w) (writeRows n w enc f xs)
    (writeBits (List.replicate ((k+1)*stride n w-xs.length*stride n w) false))

def fileFee (n w k t : ℕ) := rowsFee w t k + ((k+1)*stride n w+1)

theorem row_size (xs : List α) (g : α → Line n) (len : ∀ j ∈ xs, (enc j).length = w) :
    (payload enc (collect xs g).out).length = xs.length*stride n w := by
  induction xs with
  | nil => simp [payload,collect]
  | cons x xs ih =>
    change ((true :: (enc x ++ bits (g x).out)) ++ payload enc (collect xs g).out).length = _
    rw [List.length_append,List.length_cons,List.length_append,len x List.mem_cons_self,
      bits_length,ih (fun j hj => len j (List.mem_cons_of_mem _ hj)),List.length_cons,
      Nat.succ_mul xs.length]
    unfold stride
    omega

theorem file_written (count : xs.length ≤ k) (len : ∀ j ∈ xs, (enc j).length = w)
    (h : ∀ j ∈ xs, Gives m a (f j) (g j).out t) :
    Builds m a (fileCode n w k enc f xs) (padded n w k enc (collect xs g).out) (fileFee n w k t) := by
  rw [padded,collect_size]
  have z := (rows_written len h).cat
    (written (List.replicate ((k+1)*stride n w-xs.length*stride n w) false)) (row_size xs g len)
  exact z.more (by
    unfold fileFee rowsFee
    rw [List.length_replicate]
    have := Nat.mul_le_mul_right (w+2+t) count
    omega)

theorem file_poly {f g h : ℕ → ℕ} (l : Poly f) (u : Poly g) (v : Poly h) :
    Poly (fun n => fileFee n (f n) (g n) (h n)) := by
  have r := (Poly.const 1).add (u.mul ((l.add (.const 2)).add v))
  exact r.add (((u.add (.const 1)).mul (((Poly.const 1).add l).add digits_poly)).add (.const 1))

end PolyspacePoset.Store
