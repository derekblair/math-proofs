import MathProofs.PolyspacePoset.LayersCode
import MathProofs.PolyspacePoset.PascalCode

/-! The three row evaluators used by a join. A row program takes
an arbitrary compiled query and can call it once for each key. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n a b i j t : ℕ} {p : Machine.Matrix n} {m : Memory}
  {q r : List (Point p)} {Q : Finset (Point p)} {xs : Table p}

def fallCode (n i : ℕ) : ℕ → Segment
  | 0 => constant n 1
  | j+1 => combine true n (constant n (i-j)) (fallCode n i j)

def fallFee (n j : ℕ) := digits n+1+j*(digits n+1+overhead n)

theorem fall_ok (n i j : ℕ) :
    Gives m a (fallCode n i j) (fall n i j).out (fallFee n j) := by
  induction j with
  | zero => exact (put_word n 1).more (by simp [fallFee])
  | succ j ih =>
    rw [fallCode,fall,mul_word_eq]
    exact ((put_word n (i-j)).mul ih).more
      (by unfold fallFee; rw [Nat.succ_mul j]; omega)

theorem fall_bound (h : j ≤ n) :
    Gives m a (fallCode n i j) (fall n i j).out (fallFee n n) :=
  (fall_ok ..).more (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

theorem sum_mono {l k : ℕ} (h : l ≤ k) : sumBudget n t l ≤ sumBudget n t k :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

abbrev RowCode (p : Machine.Matrix n) := ℕ → Ask p → Segment

def rowBudget (n t : ℕ) :=
  fallFee n n + t + overhead n + (digits n+1) +
  (fallFee n n+sumBudget n t n+overhead n) +
  sumBudget n (boardQueryFee n+t+overhead n) (width n)

def Serves (m : Memory) (a : ℕ) (x : RowCode p) (y : Rows n (Point p)) (t : ℕ) :=
  ∀ i, i ≤ n → ∀ f g, Answers m a f g t →
    Gives m a (x i f) (y i g).out (rowBudget n t)

def zeroRows (r : List (Point p)) : RowCode p :=
  fun i f => combine true n (fallCode n r.length i) (f (none,none,0))

theorem zero_rows (r : List (Point p)) : Serves m a (zeroRows r) (emptyRows n r) t := by
  intro i hi f g h
  simp only [zeroRows,emptyRows,mul_word_eq]
  exact ((fall_bound (i := r.length) hi).mul (h (none,none,0) (Nat.zero_le _))).more
    (by unfold rowBudget; omega)

def forcedKey (x : Point p) (j : ℕ) : Key (Point p) :=
  (some x,if j = 0 then some x else none,if j = 0 then 0 else 1)

def forcedRows (q r : List (Point p)) : RowCode p :=
  fun j f => combine true n (fallCode n r.length j) (sumWords n (fun x => f (forcedKey x j)) q)

theorem forced_rows (hq : q.length ≤ n) (r : List (Point p)) :
    Serves m a (forcedRows q r) (Serial.forced n q r) t := by
  intro j hj f g h
  have z := total_code q (f := fun x => f (forcedKey x j)) (g := fun x => g (forcedKey x j))
    (fun x _ => h (forcedKey x j) (by
      have := x.index.isLt
      simp only [forcedKey]
      split <;> omega))
  have w := (fall_bound (m := m) (a := a) (i := r.length) hj).mul (z.more (sum_mono hq))
  simp only [Serial.forced,mul_word_eq]
  exact w.more (by unfold rowBudget; omega)

def storedRows (q r : List (Point p)) (b : ℕ) : RowCode p :=
  fun i f => if i ≤ r.length then
    sumWords n (fun k => combine true n (boardQuery b (i,k)) (f k)) (rowKeys q (q.length+i))
    else constant n 0

theorem stored_rows (hq : Enumerates q Q) (sz : Q.card ≤ n)
    (r : List (Point p)) (h : Serial.Fits xs) (d : Holds m b (image xs)) (cap : b+boardBits n ≤ a) :
    Serves m a (storedRows q r b) (fromFile (labels p) q r xs) t := by
  intro i hi f g u
  rw [storedRows,fromFile]
  split
  · have e := hq.keys (q.length+i)
    have sm : q.length+i ≤ 2*n := by rw [hq.length]; omega
    have len := e.length.le.trans (key_width sz sm)
    refine Gives.more (t := sumBudget n (boardQueryFee n+t+overhead n)
      (rowKeys q (q.length+i)).length) (total_code _ ?_) ?_
    · intro k hk
      have r := (key_degree (e.mem.mp hk)).trans sm
      have c := board_query (k := (i,k)) h d ⟨hi,r⟩ cap
      rw [mul_word_eq]
      exact c.mul (u k r)
    · exact (sum_mono len).trans (Nat.le_add_left ..)
  · exact (put_word n 0).more (by unfold rowBudget; omega)

theorem fall_poly : Poly (fun n => fallFee n n) :=
  let z := digits_poly.add (.const 1)
  z.add (Poly.var.mul (z.add overhead_poly))

theorem row_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun n => rowBudget n (f n)) := by
  have z := ((fall_poly.add h).add overhead_poly).add (digits_poly.add (.const 1))
  have w := (fall_poly.add (sum_poly h Poly.var)).add overhead_poly
  exact (z.add w).add (sum_poly ((board_query_poly.add h).add overhead_poly) width_poly)

end PolyspacePoset.Store
