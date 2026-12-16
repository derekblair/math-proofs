import MathProofs.PolyspacePoset.Pascal

/-! Local bounded-word programs. A query is allowed to rebuild the
insertion layers. There is only one recursive descent per layer.
All arithmetic on counts, including partial sums, is modular. -/

namespace PolyspacePoset.Machine

open Finset

variable {α : Type} [DecidableEq α] {n : ℕ}

/-- A common polynomial cap for a record domain or iterator. -/
def width (n : ℕ) := (2*n+2)^4

theorem width_ge (n : ℕ) : n+1 ≤ width n := by
  unfold width
  exact (show n+1 ≤ 2*n+2 by omega).trans (Nat.le_self_pow (by decide) _)

theorem grid_width {Q A : Finset α} (h : Q.card+A.card ≤ n) :
    (domain Q A).card ≤ width n :=
  (grid_card h).trans (Nat.pow_le_pow_left (by omega) _)

theorem key_width {Q : Finset α} {m : ℕ} (hq : Q.card ≤ n) (hm : m ≤ 2*n) :
    (keys Q m).card ≤ width n := by
  apply (keys_card (by omega : Q.card ≤ 2*n) hm).trans
  exact (Nat.pow_le_pow_left (show 2*n+1 ≤ 2*n+2 by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))

def insertLayer (m : ℕ) (g : Key α → Wire n) (u : Key α) : Wire n :=
  plus (plus (times (lit n u.2.2) (g (u.1,u.2.1,u.2.2-1)))
    (times (lit n (m-1-u.2.2)) (g u))) (g (u.1,none,u.2.2))

def back (R : Finset α) (m : ℕ) : ℕ → (Key α → Wire n) → Key α → Wire n
  | 0, g, v => g v
  | j+1, g, v =>
    retain (write (keys R (m+j)) (insertLayer (m+j) g)) fun t =>
      back R m j (fetch t) v

def Agrees {β : Type} (a : β → Wire n) (b : β → ℕ) := ∀ v, (a v).out = (b v : Word n)

omit [DecidableEq α] in
theorem layer_out {g : Key α → Wire n} {f : Key α → ℕ} (h : Agrees g f) (m : ℕ) :
    Agrees (insertLayer m g) (afterPut m f) := by
  intro u
  simp only [insertLayer,afterPut,plus,times,lit,h _,Nat.cast_add,Nat.cast_mul]

theorem back_out (R : Finset α) (m j : ℕ) {g : Key α → Wire n} {f : Key α → ℕ}
    (h : Agrees g f) : Agrees (back R m j g) (pull R m j f) := by
  induction j generalizing g f with
  | zero => exact h
  | succ j ih =>
    intro v
    simp only [back,pull,retain,write_out _ _ _ (fun u _ => layer_out h (m+j) u)]
    exact ih (fun u => fetch_out _ u) v

def layerBudget (n : ℕ) := loop (width n) (3*(width n+1)+6)
def backBudget (n j : ℕ) := j*(layerBudget n+1)+(width n+1)

theorem back_bound {R : Finset α} {m j : ℕ} (hr : R.card ≤ n) (hm : m+j ≤ 2*n)
    {g : Key α → Wire n} (hg : ∀ u, localCost (g u) (width n+1)) (v : Key α) :
    localCost (back R m j g v) (backBudget n j) := by
  induction j generalizing g with
  | zero => simpa [back,backBudget] using hg v
  | succ j ih =>
    let t := write (keys R (m+j)) (insertLayer (m+j) g)
    have hw := key_width (m := m+j) hr (by omega)
    have a : localCost t (layerBudget n) := by
      apply write_bound hw
      intro u _
      exact local_mono (add_bound (add_bound (mul_bound (lit_bound ..) (hg _))
        (mul_bound (lit_bound ..) (hg _))) (hg _)) (by omega)
    have b : t.out.card ≤ width n := by
      simp only [t,write,Multiset.card_map]
      exact hw
    have c := ih (by omega) (g := fetch t.out) (fun _ => Nat.add_le_add_right b 1)
    change t.cost.time + (back R m j (fetch t.out) v).cost.time + 1 ≤ backBudget n (j+1)
    unfold localCost at a c
    rw [backBudget,Nat.succ_mul j]
    unfold backBudget at c
    omega

abbrev Board (α : Type) (n : ℕ) := Tape (ℕ × Key α) n
abbrev RowOp (α : Type) (n : ℕ) := ℕ → (Key α → Wire n) → Wire n

def read (Q A : Finset α) (t : Board α n) : RowOp α n :=
  fun k g => if k ≤ A.card then
    reduce (keys Q (Q.card+k)) fun u => times (fetch t (k,u)) (g u)
  else lit n 0

def zeros (n : ℕ) (A : Finset α) : RowOp α n :=
  fun k g => times (descending n A.card k) (g (none,none,0))

def dependents (n : ℕ) (Q B : Finset α) : RowOp α n :=
  fun r g => times (descending n B.card r) (reduce Q fun x =>
    g (some x,if r = 0 then some x else none,if r = 0 then 0 else 1))

def Represents (a : RowOp α n) (b : Distribution α) :=
  ∀ k g f, Agrees g f → (a k g).out = (b k f : Word n)

def rowBudget (n t : ℕ) := loop (width n) (width n+1+t+1)+(2*n+2)

def Affordable (a : RowOp α n) :=
  ∀ k, k ≤ n → ∀ g t, (∀ u, localCost (g u) t) → localCost (a k g) (rowBudget n t)

theorem read_out (Q A : Finset α) (t : Grid α) :
    Represents (read Q A (encode n t)) (readBins Q A t) := by
  intro k g f h
  dsimp only [read,readBins]
  split
  · apply reduce_cast
    intro u _
    simp only [times,fetch_out,contribution_eq,h _,Nat.cast_mul]
  · rfl

omit [DecidableEq α] in
theorem zeros_out (A : Finset α) : Represents (zeros n A) (blank A) := by
  intro k g f h
  simp only [zeros,blank,times,descending_out,h _,Nat.cast_mul]

omit [DecidableEq α] in
theorem dependents_out (Q B : Finset α) :
    Represents (dependents n Q B) (constrainedBins Q B) := by
  intro r g f h
  simp only [dependents,constrainedBins,times,descending_out,reduce_out,h _,Nat.cast_mul,Nat.cast_sum]

theorem read_bound {Q A : Finset α} {t : Board α n} (hq : Q.card ≤ n)
    (ht : t.card ≤ width n) : Affordable (read Q A t) := by
  intro k hk g b hg
  dsimp only [read]
  split
  · apply local_mono _ (Nat.le_add_right _ (2*n+2))
    apply reduce_local (key_width hq (by omega))
    intro u _
    exact mul_bound (a := fetch t (k,u)) (Nat.add_le_add_right ht 1) (hg _)
  · exact local_mono (lit_bound ..) (by unfold rowBudget; omega)

omit [DecidableEq α] in
theorem zeros_bound (A : Finset α) : Affordable (zeros n A) := by
  intro k hk g b hg
  have h : b ≤ width n*(width n+1+b+1) :=
    (show b ≤ width n+1+b+1 by omega).trans (Nat.le_mul_of_pos_left _ (by have := width_ge n; omega))
  exact local_mono (mul_bound (descending_bound _ hk) (hg _)) (by unfold rowBudget loop; omega)

omit [DecidableEq α] in
theorem dependents_bound {Q : Finset α} (hq : Q.card ≤ n) (B : Finset α) :
    Affordable (dependents n Q B) := by
  intro k hk g b hg
  have h : Q.card ≤ width n := hq.trans ((Nat.le_succ _).trans (width_ge n))
  have e := Nat.mul_le_mul_left (width n) (show b ≤ width n+1+b+1 by omega)
  unfold dependents
  apply local_mono (mul_bound (descending_bound _ hk) (reduce_local h (fun _ _ => hg _)))
  unfold rowBudget loop
  omega

variable [PartialOrder α] [DecidableLT α]

def merge (L R : Finset α) (e : ℕ) (left right : RowOp α n) : RowOp α n :=
  fun k g => reduce (range (k+1)) fun i => reduce (range (k-i+1)) fun r =>
    left i fun u => times (coeff n (e-i) (k-i-r))
      (right r (back R (R.card+r) (k-i-r) fun v => g (glue (L.card+i) u v)))

theorem merge_out (L R : Finset α) (e : ℕ) {l r : RowOp α n} {a b : Distribution α}
    (hl : Represents l a) (hr : Represents r b) :
    Represents (merge L R e l r) (splitScore L R e a b) := by
  intro k g f h
  apply reduce_cast
  intro i _
  apply reduce_cast
  intro j _
  apply hl
  intro u
  simp only [times,coeff_out,Nat.cast_mul]
  exact congrArg (_ * ·) (hr _ _ _ (back_out R _ _ (fun v => h (glue (L.card+i) u v))))

def mergeBudget (n : ℕ) :=
  loop (width n) (loop (width n)
    (rowBudget n (coeffBudget n+rowBudget n (backBudget n n)+1)))

theorem merge_bound (L : Finset α) {R : Finset α} {e : ℕ} (he : e ≤ n) {l r : RowOp α n}
    (hl : Affordable l) (hr : Affordable r) (hs : R.card ≤ n) {k : ℕ} (hk : k ≤ n)
    {g : Key α → Wire n} (hg : ∀ u, localCost (g u) (width n+1)) :
    localCost (merge L R e l r k g) (mergeBudget n) := by
  have hw := width_ge n
  apply reduce_local (by rw [card_range]; omega)
  intro i hi
  rw [mem_range] at hi
  apply reduce_local (by rw [card_range]; omega)
  intro j hj
  rw [mem_range] at hj
  apply hl i (by omega)
  intro u
  apply mul_bound (coeff_bound (by omega) _)
  apply hr j (by omega)
  intro v
  apply local_mono (back_bound hs (by omega) (fun w => hg (glue (L.card+i) u w)) v)
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

end PolyspacePoset.Machine
