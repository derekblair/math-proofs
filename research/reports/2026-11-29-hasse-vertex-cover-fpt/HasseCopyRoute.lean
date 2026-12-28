import HasseUnaryRoute

/-! Random access to either half of a unary copy. Both scratch
stacks have their actual contents at the intervening jump. Use the
original end-to-end run for the normalized final packed store. -/
namespace HasseCounting.Stack.Packed
variable {K : Type} [DecidableEq K] {p : Flow K}
set_option maxHeartbeats 1200000

theorem Route.repack {r : Route p} {s t : Memory K} {n : ℕ} (ok : r.Valid s)
    (same : r.ticks = n) (run : Runs p (unpack s) (unpack t) n) :
    (⟨n, t, r.point⟩ : Route p).Valid s := by
  intro L P site
  refine ⟨run.trace site.placed, ?_⟩
  intro j lt
  exact (ok site).2 j (lt.trans_eq same.symm)

def copyRoute (X Y T : K) (x y : ℕ) (s : Memory K) : Route (copyAll X Y T) :=
  let first := forkRoute X T Y x y s
  let both := first.join (moveRoute T X x 0 first.finish)
  ⟨2*x+2, marks s Y (x+y), both.point⟩

theorem copy_valid {X Y T : K} {x y : ℕ} {s : Memory K} (ne : [X,Y,T].Nodup)
    (hx : unpack s X = unary x) (hy : unpack s Y = unary y) (ht : unpack s T = []) :
    (copyRoute X Y T x y s).Valid s := by
  let first := forkRoute X T Y x y s
  have left : first.Valid s := fork_valid ne hx hy ht
  have endRun := Layout.copyU_exact ne hx hy ht rfl
  have h := ne
  nodup_ne h
  have right : (moveRoute T X x 0 first.finish).Valid first.finish := by
    refine move_valid (by assumption) ?_ ?_
    · simp [first, forkRoute, flat, unpack_marks, *]
    · simp [first, forkRoute, flat, unpack_marks, *]
  refine Route.repack (left.join right) ?_ ?_
  · change (x+1)+(x+1) = 2*x+2
    omega
  · rw [unpack_marks]
    exact endRun

def twiceRoute (X Y T : K) (x : ℕ) (s : Memory K) : Route (Layout.dbl X Y T) :=
  let a := copyRoute X Y T x 0 s
  let b := copyRoute Y X T x x a.finish
  let all := a.join (b.join (dropRoute Y x b.finish))
  ⟨Layout.dblCost x, marks s X (2*x), all.point⟩

theorem twice_valid {X Y T : K} {x : ℕ} {s : Memory K} (ne : [X,Y,T].Nodup)
    (hx : unpack s X = unary x) (hy : unpack s Y = []) (ht : unpack s T = []) :
    (twiceRoute X Y T x s).Valid s := by
  let a := copyRoute X Y T x 0 s
  let b := copyRoute Y X T x x a.finish
  have va : a.Valid s := copy_valid (y := 0) ne hx hy ht
  have endRun := Layout.dbl_exact ne hx hy ht
  have h := ne
  nodup_ne h
  have vb : b.Valid a.finish := by
    refine copy_valid (by nodup_intro) ?_ ?_ ?_
    · simp [a, copyRoute, unpack_marks]
    · simp [a, copyRoute, unpack_marks, *]
    · simp [a, copyRoute, unpack_marks, *]
  have vc : (dropRoute Y x b.finish).Valid b.finish := by
    apply drop_valid
    simp [b, a, copyRoute, unpack_marks, *]
  refine Route.repack (va.join (vb.join vc)) rfl ?_
  rw [unpack_marks]
  exact endRun

end HasseCounting.Stack.Packed
