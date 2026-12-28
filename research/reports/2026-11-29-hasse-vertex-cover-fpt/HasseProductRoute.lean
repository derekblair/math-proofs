import HasseRowRoute

/-! Random access to a complete unary multiplication. An incoming
destination may already be occupied. Its old marks stay below all
the copies, including in a partially completed row. -/
namespace HasseCounting.Stack.Packed

variable {K : Type} [DecidableEq K]
set_option maxHeartbeats 1800000

def rowHead (X S Z : K) (x y z : ℕ) (s : Memory K) (i : ℕ) :=
  marks (marks (marks s X (x-i)) S i) Z (i*y+z)

def rowEnter (X S Z : K) (x y z : ℕ) (s : Memory K) (i : ℕ) :=
  marks (marks (rowHead X S Z x y z s i) X (x-(i+1))) S (i+1)

def productRows (X S Y Z T : K) (x y z : ℕ) (s : Memory K) :
    Route (.loop (timesCode X S) (copyAll Y Z T)) :=
  rowRoute (timesCode X S) x (2*y+2) (rowHead X S Z x y z s)
    (fun i => copyRoute Y Z T y (i*y+z) (rowEnter X S Z x y z s i))

theorem product_rows_valid {X S Y Z T : K} {x y z : ℕ} {s : Memory K}
    (ne : [X,S,Y,Z,T].Nodup) (hx : unpack s X = unary x) (hs : unpack s S = [])
    (hy : unpack s Y = unary y) (hz : unpack s Z = unary z) (ht : unpack s T = []) :
    (productRows X S Y Z T x y z s).Valid s := by
  nodup_ne ne
  unfold productRows
  refine row_valid (enter := rowEnter X S Z x y z s) ?_ ?_ ?_ ?_
  · simp only [rowHead, unpack_marks, Nat.sub_zero, Nat.zero_mul, Nat.zero_add,
      unary_zero, ← hx, ← hs, ← hz, Function.update_eq_self]
  · intro i lt
    have dec : unary (x-i) = true :: unary (x-(i+1)) := by
      rw [show x-i = x-(i+1)+1 by omega, unary_succ]
    let v := rowHead X S Z x y z s i
    have a : unpack v X = true :: unary (x-(i+1)) := by
      simp [v, rowHead, unpack_marks, *]
    have b : unpack v S = unary i := by simp [v, rowHead, unpack_marks, *]
    change execute (timesCode X S) (unpack v) =
      (some true, unpack (marks (marks v X (x-(i+1))) S (i+1)))
    simp only [timesCode, execute, a, List.head?_cons, List.tail_cons,
      Function.update_of_ne (show S ≠ X by assumption), b, unpack_marks,
      show true :: unary i = unary (i+1) from (unary_succ i).symm]
  · intro i _
    refine ⟨copy_valid (by nodup_intro) ?_ ?_ ?_, rfl, ?_⟩
    · simp [rowEnter, rowHead, unpack_marks, *]
    · simp [rowEnter, rowHead, unpack_marks, *]
    · simp [rowEnter, rowHead, unpack_marks, *]
    · have add : y + (i*y+z) = (i+1)*y+z := by ring
      dsimp only [copyRoute]
      simp only [rowEnter, rowHead, unpack_marks, add]
      funext k
      chain_at k [X,S,Z]
  · let v := rowHead X S Z x y z s x
    have empty : unpack v X = [] := by simp [v, rowHead, unpack_marks, *]
    change execute (timesCode X S) (unpack v) = (some false, unpack v)
    simp only [timesCode, execute, empty, List.head?_nil, List.tail_nil]
    rw [← empty, Function.update_eq_self]

def productRoute (X S Y Z T : K) (x y z : ℕ) (s : Memory K) : Route (Layout.mulU X S Y Z T) :=
  let rows := productRows X S Y Z T x y z s
  let all := rows.join (moveRoute S X x 0 rows.finish)
  ⟨Layout.mulUCost x y, marks s Z (x*y+z), all.point⟩

theorem product_valid {X S Y Z T : K} {x y z : ℕ} {s : Memory K}
    (ne : [X,S,Y,Z,T].Nodup) (hx : unpack s X = unary x) (hs : unpack s S = [])
    (hy : unpack s Y = unary y) (hz : unpack s Z = unary z) (ht : unpack s T = []) :
    (productRoute X S Y Z T x y z s).Valid s := by
  let rows := productRows X S Y Z T x y z s
  have first : rows.Valid s := product_rows_valid ne hx hs hy hz ht
  have endRun := Layout.mulU_exact' ne hx hs hy hz ht rfl
  nodup_ne ne
  have last : (moveRoute S X x 0 rows.finish).Valid rows.finish := by
    refine move_valid (by assumption) ?_ ?_
    · simp [rows, productRows, rowRoute, rowHead, unpack_marks, *]
    · simp [rows, productRows, rowRoute, rowHead, unpack_marks, *]
  refine Route.repack (first.join last) ?_ ?_
  · change x*(2*y+2+1)+1+(x+1) = x*(2*y+2+1)+x+2
    omega
  · rw [unpack_marks]
    exact endRun

end HasseCounting.Stack.Packed
