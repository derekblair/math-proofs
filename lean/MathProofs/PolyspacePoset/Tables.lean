import MathProofs.PolyspacePoset.Cursors

/-! Rebuild Pascal rows and insertion layers on sequential files.
Every controller has finitely many counters. Degree counters are
advanced one unary position at a time. -/

namespace PolyspacePoset.Serial

open Machine
variable {n : ℕ} {α : Type}

def pascalEntry (t : File n ℕ) : ℕ → Line n
  | 0 => put n 1
  | i+1 => add (locate natural t i) (locate natural t (i+1))

def triangle (n : ℕ) : ℕ → Run (File n ℕ)
  | 0 => collect (List.range 1) fun _ => put n 1
  | a+1 => save n (triangle n a) fun t => collect (List.range (a+2)) (pascalEntry t)

def choose (n a k : ℕ) := save n (triangle n a) fun t => locate natural t k

def fall (n a : ℕ) : ℕ → Line n
  | 0 => put n 1
  | i+1 => mul (put n (a-i)) (fall n a i)

theorem triangle_sim (n a : ℕ) : OnDisk n (triangle n a) (pascal n a) := by
  induction a with
  | zero =>
    rw [triangle,pascal]
    exact collect_sim (enumerate_range _) (fun _ _ => put_sim ..)
  | succ a ih =>
    rw [triangle,pascal]
    apply save_sim ih
    apply collect_sim (enumerate_range _)
    intro i _
    cases i with
    | zero => exact put_sim ..
    | succ i => exact add_sim (locate_sim ..) (locate_sim ..)

theorem choose_sim (n a k : ℕ) : Tracks n (choose n a k) (coeff n a k) := by
  unfold choose coeff
  apply save_sim (triangle_sim ..)
  exact locate_sim ..

theorem fall_sim (n a k : ℕ) : Tracks n (fall n a k) (descending n a k) := by
  induction k with
  | zero => exact put_sim ..
  | succ i ih => exact mul_sim (put_sim ..) ih

abbrev Query (n : ℕ) (α : Type) := Key α → Line n
abbrev MatrixFile (n : ℕ) (α : Type) := File n (ℕ × Key α)
abbrev Rows (n : ℕ) (α : Type) := ℕ → Query n α → Line n

def Corresponds (f : Query n α) (g : Key α → Wire n) :=
  ∀ u, Tracks n (f u) (g u)

def Aligned (x : Rows n α) (y : RowOp α n) :=
  ∀ k f g, Corresponds f g → Tracks n (x k f) (y k g)

def bumpLayer (m : ℕ) (f : Query n α) (u : Key α) : Line n :=
  add (add (mul (put n u.2.2) (f (u.1,u.2.1,u.2.2-1)))
    (mul (put n (m-1-u.2.2)) (f u))) (f (u.1,none,u.2.2))

def layers (c : Compare α) (R : List α) (m : ℕ) :
    ℕ → Query n α → Query n α
  | 0, f, v => f v
  | j+1, f, v =>
    save n (collect (rowKeys R (m+j)) (bumpLayer (m+j) f)) fun t =>
      layers c R m j (locate (compareKey c) t) v

def emptyRows (n : ℕ) (a : List α) : Rows n α :=
  fun i f => mul (fall n a.length i) (f (none,none,0))

def forced (n : ℕ) (q a : List α) : Rows n α :=
  fun r f => mul (fall n a.length r) (total q fun x =>
    f (some x,if r = 0 then some x else none,if r = 0 then 0 else 1))

def fromFile (c : Compare α) (q a : List α) (t : MatrixFile n α) : Rows n α :=
  fun i f => if i ≤ a.length then
    total (rowKeys q (q.length+i)) fun u => mul (locate (compareIndex c) t (i,u)) (f u)
  else put n 0

theorem emptyRows_sim {a : List α} {A : Finset α} (h : Enumerates a A) :
    Aligned (emptyRows n a) (zeros n A) := by
  intro k f g e
  unfold emptyRows zeros
  rw [h.length]
  exact mul_sim (fall_sim ..) (e _)

theorem forced_sim {q a : List α} {Q A : Finset α} (hq : Enumerates q Q) (ha : Enumerates a A) :
    Aligned (forced n q a) (dependents n Q A) := by
  intro k f g e
  unfold forced dependents
  rw [ha.length]
  exact mul_sim (fall_sim ..) (total_sim hq (fun _ _ => e _))

variable [DecidableEq α]

theorem layers_sim (c : Compare α) {r : List α} {R : Finset α}
    (hr : Enumerates r R) (m j : ℕ) {f : Query n α} {g : Key α → Wire n}
    (h : Corresponds f g) : Corresponds (layers c r m j f) (back R m j g) := by
  induction j generalizing f g with
  | zero => exact h
  | succ j ih =>
    intro v
    rw [layers,back]
    have t : OnDisk n (collect (rowKeys r (m+j)) (bumpLayer (m+j) f))
        (write (keys R (m+j)) (insertLayer (m+j) g)) :=
      collect_sim (hr.keys _) fun u _ => add_sim (add_sim
        (mul_sim (put_sim ..) (h _)) (mul_sim (put_sim ..) (h _))) (h _)
    apply save_sim t
    exact ih (fun _ => locate_sim ..) v

theorem fromFile_sim (c : Compare α) {q a : List α} {Q A : Finset α}
    (hq : Enumerates q Q) (ha : Enumerates a A) (t : MatrixFile n α) :
    Aligned (fromFile c q a t) (read Q A (n := n) t) := by
  intro k f g e
  unfold fromFile Machine.read
  rw [ha.length,hq.length]
  split
  · exact total_sim (hq.keys _) fun u _ => mul_sim (locate_sim ..) (e _)
  · exact put_sim ..

variable [PartialOrder α] [DecidableLT α]

def joinRows (c : Compare α) (l r : List α) (e : ℕ) (x y : Rows n α) : Rows n α :=
  fun k f => total (List.range (k+1)) fun i => total (List.range (k-i+1)) fun j =>
    x i fun u => mul (choose n (e-i) (k-i-j))
      (y j (layers c r (r.length+j) (k-i-j) fun v => f (glue (l.length+i) u v)))

theorem joinRows_sim (c : Compare α) {l r : List α} {L R : Finset α}
    (hl : Enumerates l L) (hr : Enumerates r R) (e : ℕ)
    {x y : Rows n α} {a b : RowOp α n} (hx : Aligned x a) (hy : Aligned y b) :
    Aligned (joinRows c l r e x y) (merge L R e a b) := by
  intro k f g h
  unfold joinRows merge
  rw [hr.length,hl.length]
  apply total_sim (enumerate_range _)
  intro i _
  apply total_sim (enumerate_range _)
  intro j _
  apply hx
  intro u
  apply mul_sim (choose_sim ..)
  apply hy
  exact layers_sim c hr _ _ (fun v => h _)

end PolyspacePoset.Serial
