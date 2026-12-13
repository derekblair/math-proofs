import MathProofs.IdealRefresh.Model

/-! # Counting the eight conditional worlds

For each pair of replies the decoder gets to select one key. Summing
the largest cell counts is an upper bound for every decoder.
-/
namespace IdealRefresh

def cell (f g : Table) (b c : Bool) (k : Key) : ℕ :=
  let test := fun y => if lbit f (k,y) = b ∧ rbit g (k,y) = c then 1 else 0
  test true + test false

def largest (f g : Table) (b c : Bool) : ℕ :=
  let n := cell f g b c
  max (max (n (true,true)) (n (true,false))) (max (n (false,true)) (n (false,false)))

def branch (f g : Table) (b : Bool) :=
  largest f g b true + largest f g b false

def total (f g : Table) := branch f g true + branch f g false

private theorem cell_le (f g : Table) (b c : Bool) (k : Key) :
    cell f g b c k ≤ largest f g b c := by
  rcases k with ⟨x,t⟩
  cases x <;> cases t <;> simp [largest, le_max_iff]

private theorem cell_sum (f g : Table) (b c : Bool) (k : Key) :
    cell f g b c k = ∑ e : Core,
      if lbit f e = b ∧ rbit g e = c then hit k e.1 else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
  · rw [Fintype.sum_bool]
    simp [hit, cell]
  · intro a _ ha
    simp [hit, Ne.symm ha]
  · simp

theorem decode_le (f : Table) (g : Bool → Table) (d : Bool → Bool → Key) :
    coreScore (fun e => d (lbit f e) (rbit (g (lbit f e)) e)) ≤
      branch f (g true) true + branch f (g false) false := by
  have h : ∀ (e : Core),
      (∑ b : Bool, ∑ c : Bool, if lbit f e = b ∧ rbit (g b) e = c
          then hit (d b c) e.1 else 0) =
        hit (d (lbit f e) (rbit (g (lbit f e)) e)) e.1 := by
    intro e
    simp [ite_and, Finset.sum_ite_irrel]
  calc
    _ = ∑ b : Bool, ∑ c : Bool, cell f (g b) b c (d b c) := by
      simp only [cell_sum]
      conv_rhs =>
        enter [2, b]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      simp only [h, coreScore]
    _ ≤ ∑ b : Bool, ∑ c : Bool, largest f (g b) b c :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => cell_le _ _ _ _ _
    _ = _ := by simp only [Fintype.sum_bool, branch]

/-- The first reply isolates a singleton precisely when its branch needs
one extra unit above the number of selected entries. -/
def cap (f : Table) (b : Bool) : ℕ :=
  let n := fun x y => if f x y = b then 1 else 0
  let k := n true true + n true false + n false true + n false false
  if k = 1 then 2 else k

def averageFour (f g : Table) :=
  let u := fun r q => total (flipRow f r) (flipRow g q)
  (u true true + u true false) + (u false true + u false false)

private def both (p : Bool → Bool) := p true && p false
private def tables (p : Table → Bool) :=
  both fun a => both fun b => both fun c => both fun d =>
    p (fun x y => if x then (if y then a else b) else if y then c else d)

private theorem both_all {p : Bool → Bool} (h : both p) (x : Bool) : p x := by
  cases x <;> simp_all [both]

private theorem tables_all {p : Table → Bool} (h : tables p) (f : Table) : p f := by
  have e := both_all (both_all (both_all (both_all h (f true true)) (f true false))
    (f false true)) (f false false)
  convert e using 1
  congr 1
  funext x y
  cases x <;> cases y <;> rfl

private def check (f g : Table) :=
  decide (cap f true + cap f false ≤ 5) &&
  decide (branch f g true ≤ cap f true) &&
  decide (branch f g false ≤ cap f false) &&
  decide (averageFour f g ≤ 16)

private theorem rows : (tables fun f => tables (check f)) = true := by
  decide +kernel

theorem row_bounds (f g : Table) :
    cap f true + cap f false ≤ 5 ∧ branch f g true ≤ cap f true ∧
    branch f g false ≤ cap f false ∧ averageFour f g ≤ 16 := by
  have h := tables_all (tables_all rows f) g
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem adaptive_core (f : Table) (g : Bool → Table) (d : Bool → Bool → Key) :
    coreScore (fun e => d (lbit f e) (rbit (g (lbit f e)) e)) ≤ 5 := by
  have a := row_bounds f (g true)
  have b := row_bounds f (g false)
  exact (decode_le f g d).trans ((Nat.add_le_add a.2.1 b.2.2.1).trans a.1)

end IdealRefresh
