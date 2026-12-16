import MathProofs.PolyspacePoset.Machine

/-! Pascal rows and descending products in the residue ring.
Neither factorial division nor an unbounded natural-number literal
is required when evaluating a coefficient. -/

namespace PolyspacePoset.Machine
open Finset

variable {n : ℕ}

def pascalCell (t : Tape ℕ n) : ℕ → Wire n
  | 0 => lit n 1
  | i+1 => plus (fetch t i) (fetch t (i+1))

def pascal (n : ℕ) : ℕ → Job (Tape ℕ n)
  | 0 => write (range 1) (fun _ => lit n 1)
  | a+1 => retain (pascal n a) fun t => write (range (a+2)) (pascalCell t)

def coeff (n a k : ℕ) := retain (pascal n a) fun t => fetch t k

theorem read_row {a k : ℕ} {f : ℕ → Wire n}
    (h : ∀ i ≤ a, (f i).out = (a.choose i : Word n)) :
    (fetch (write (range (a+1)) f).out k).out = (a.choose k : Word n) := by
  simp only [write,fetch,Multiset.map_map]
  change (∑ u ∈ range (a+1), if u = k then (f u).out else 0) = _
  by_cases hk : k ≤ a
  · simp [hk,h k hk]
  · simp [hk,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hk)]

theorem pascal_out (n a k : ℕ) :
    (fetch (pascal n a).out k).out = (a.choose k : Word n) := by
  induction a generalizing k with
  | zero =>
    apply read_row
    intro i hi
    obtain rfl : i = 0 := by omega
    rfl
  | succ a ih =>
    rw [pascal]
    apply read_row
    intro i _
    cases i with
    | zero => simp [pascalCell,lit]
    | succ i => simp only [pascalCell,plus,ih,Nat.choose_succ_succ,Nat.cast_add]

theorem coeff_out (n a k : ℕ) : (coeff n a k).out = (a.choose k : Word n) :=
  pascal_out n a k

theorem pascal_size (n a : ℕ) : (pascal n a).out.card = a+1 := by
  cases a <;> simp [pascal,retain,write]

def eachRow (n : ℕ) := loop (n+1) (n+2+(n+2)+1)+1
def coeffBudget (n : ℕ) := (n+1)*eachRow n + (n+2) + 1

theorem pascal_bound {a : ℕ} (h : a ≤ n) :
    localCost (pascal n a) ((a+1)*eachRow n) := by
  induction a with
  | zero =>
    rw [pascal,zero_add,one_mul,eachRow]
    apply local_mono _ (Nat.le_succ _)
    exact write_bound (by rw [card_range]; omega)
      (fun _ _ => local_mono (lit_bound ..) (by omega))
  | succ a ih =>
    have e := pascal_size n a
    have t : localCost (write (range (a+2)) (pascalCell (pascal n a).out))
        (loop (n+1) (n+2+(n+2)+1)) := by
      apply write_bound (by rw [card_range]; omega)
      intro i _
      cases i with
      | zero => exact local_mono (lit_bound ..) (by omega)
      | succ i =>
        have b (j) : localCost (fetch (pascal n a).out j) (n+2) := by
          change (pascal n a).out.card + 1 ≤ _
          omega
        exact add_bound (b _) (b _)
    rw [pascal,Nat.succ_mul]
    rw [eachRow,← Nat.add_assoc]
    exact (retain_bound (f := fun t => write (range (a+2)) (pascalCell t))
      (local_within (ih (by omega))) (local_within t)).1

theorem coeff_bound {a : ℕ} (ha : a ≤ n) (k : ℕ) :
    localCost (coeff n a k) (coeffBudget n) := by
  have h : localCost (fetch (pascal n a).out k) (n+2) := by
    change (pascal n a).out.card+1 ≤ _
    rw [pascal_size]
    omega
  exact (retain_bound (f := fun t => fetch t k)
    (local_within (local_mono (pascal_bound ha) (Nat.mul_le_mul_right _ (Nat.succ_le_succ ha))))
    (local_within h)).1

def descending (n a : ℕ) : ℕ → Wire n
  | 0 => lit n 1
  | k+1 => times (lit n (a-k)) (descending n a k)

theorem descending_out (n a k : ℕ) : (descending n a k).out = (falling a k : Word n) := by
  rw [falling,Nat.mul_comm,← Nat.descFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => rfl
  | succ k ih => simp only [descending,times,lit,ih,Nat.descFactorial_succ,Nat.cast_mul]

theorem descending_bound (a : ℕ) {k : ℕ} (h : k ≤ n) :
    localCost (descending n a k) (2*n+1) := by
  suffices (descending n a k).cost.time = 2*k+1 by unfold localCost; omega
  clear h
  induction k with
  | zero => rfl
  | succ k ih => simp only [descending,times,together,lit,unit,ih]; omega

end PolyspacePoset.Machine
