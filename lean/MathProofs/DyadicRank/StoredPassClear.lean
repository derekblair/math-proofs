import MathProofs.DyadicRank.StoredPassSample

/-! The row-major square is overwritten in increasing address order.
Each cell needs its old content, the sample and the saved normal. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
open Site Action Code

def Norm (a b : ℕ) (h : Store) (u : Array ℕ) :=
  ∀ y < a, h (record (b+1+y)) = cell u y

def eraseCell (q a b k : ℕ) : Code Unit :=
  read (mat k) fun z => read (sampleCell (k/a)) fun v =>
    read (record (b+1+k%a)) fun u => write (mat k) ((z+q-v*u%q)%q) (done ())

def cellLog (a b k : ℕ) :=
  [rd (mat k),rd (sampleCell (k/a)),rd (record (b+1+k%a)),wr (mat k)]

def gridLog (a b : ℕ) :=
  (List.range a).flatMap fun x => (List.range a).flatMap fun y =>
    [rd (mat (x*a+y)),rd (sampleCell x),rd (record (b+1+y)),wr (mat (x*a+y))]

theorem rows_order (n a : ℕ) (f : ℕ → List Action) :
    (List.range (n*a)).flatMap f = (List.range n).flatMap fun x =>
      (List.range a).flatMap fun y => f (x*a+y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,List.range_add,List.range_succ,List.flatMap_append,
      List.flatMap_append,List.flatMap_singleton,ih,List.flatMap_map]
    rfl

theorem grid_order (a b : ℕ) : gridLog a b = (List.range (a*a)).flatMap (cellLog a b) := by
  rw [rows_order]
  unfold gridLog
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  refine List.map_congr_left fun x _ => congrArg List.flatten ?_
  apply List.map_congr_left
  intro y hy
  have h := List.mem_range.mp hy
  simp only [cellLog,hit_key_div (Nat.zero_lt_of_lt h) h,hit_key_mod h]

variable {q w a b : ℕ} {h : Store} {m v u : Array ℕ}

theorem erase_spec (hq : 0 < q) (hw : q ≤ 2^w) (hm : Square a h m)
    (hv : Vector a h (cell v)) (hu : Norm a b h u) :
    ∃ g, Steps w (loop (eraseCell q a b) (List.range (a*a))) h () g (gridLog a b) ∧
      Square a g (clear q a m v u) ∧ (∀ s, (∀ j < a*a, s ≠ mat j) → g s = h s) := by
  rw [grid_order]
  unfold Square
  refine sweep mat _ _ _ (fun _ _ e => Site.mat.inj e) ?_
  intro k hk r hr
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have hx : k/a < a := (Nat.div_lt_iff_lt_mul ha).mpr hk
  refine .get (.get (.get (.put ((Nat.mod_lt _ hq).trans_le hw) ?_)))
  rw [hr _ (.inr rfl),hm k hk,hr (sampleCell _) (.inl (by simp)),hv _ hx,
    hr (record _) (.inl (by simp)),hu _ (Nat.mod_lt k ha),clear,read_cell _ _ hk]
  exact .stop

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
