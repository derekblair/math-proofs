import MathProofs.PolyspacePoset.Recurrence
import MathProofs.PolyspacePoset.Traversal

/-! The evaluator uses a fixed-length vector for each call. Its only
recursive calls are the two child tables of a successful split. -/

namespace PolyspacePoset

open Finset

abbrev Table (a : ℕ) := Vector ℕ (a+1)

def table (a : ℕ) (f : ℕ → ℕ) : Table a := Vector.ofFn fun k => f k.val

def entry {a : ℕ} (t : Table a) (k : ℕ) : ℕ := if h : k ≤ a then t[k] else 0

theorem entry_table {a k : ℕ} (hk : k ≤ a) (f : ℕ → ℕ) :
    entry (table a f) k = f k := by simp [entry, hk, table]

variable {α : Type*} [DecidableEq α] [PartialOrder α] [DecidableLT α]

def counting : Rules α where
  State A := Table A.card
  emptyCore _ A := table A.card (falling A.card)
  oneCore Q A := table A.card (singletonRow Q A)
  start _ A := table A.card (fun _ => 0)
  join Q A L left right acc :=
    let R := Q \ L
    let E := early R A
    table A.card fun k =>
      entry acc k + combine E.card R.card (entry left) (entry right) k

variable {xs : List α} {Q A : Finset α}

theorem evaluate_correct (hn : xs.Nodup) (hq : Q ⊆ xs.toFinset) (f : Family Q A)
    {fuel : ℕ} (hf : Q.card ≤ fuel) :
    entry (walk counting xs fuel Q A) = countRow Q A := by
  induction fuel generalizing Q A with
  | zero =>
    have h : Q = ∅ := card_eq_zero.mp (by omega)
    subst Q
    funext k
    by_cases hk : k ≤ A.card
    · rw [walk]
      change entry (table A.card (falling A.card)) k = _
      rw [entry_table hk, countRow_emptyCore f]
      rfl
    · simp [entry,hk,countRow_zero (Q := ∅) (lt_of_not_ge hk)]
  | succ fuel ih =>
    funext k
    by_cases hk : k ≤ A.card
    swap
    · simp [entry,hk,countRow_zero (Q := Q) (lt_of_not_ge hk)]
    rw [walk]
    split
    next h =>
      obtain rfl := card_eq_zero.mp h
      change entry (table A.card (falling A.card)) k = _
      rw [entry_table hk, countRow_emptyCore f]
      rfl
    next h0 =>
      split
      next h1 =>
        change entry (table A.card (singletonRow Q A)) k = _
        rw [entry_table hk, countRow_one f h1]
      next h1 =>
        have hd : Q.card / 2 < Q.card := by omega
        rw [countRow_split f hd]
        let price := fun L : Finset α =>
          let R := Q \ L
          let E := early R A
          combine E.card R.card (countRow L E) (countRow R (A \ E)) k
        have inc (L) (hl : Ideal Q L (Q.card / 2)) (b : Table A.card) :
            entry (counting.step (walk counting xs fuel) Q A L b) k = entry b k + price L := by
          have size := hl.size
          have balance := hl.balance
          have left := ih (hl.sub.trans hq) (left_family f hl.sub) (by omega)
          have right := ih (sdiff_subset.trans hq) (right_family f L) (by omega)
          dsimp only [Rules.step, counting] at left right ⊢
          rw [entry_table hk, left, right]
        have eq := sweep_sum hn hq _ (fun b : Table A.card => entry b k) price inc
          (table A.card (fun _ => 0))
        rw [entry_table hk, Nat.zero_add] at eq
        exact eq

/-- Compute the full optional-label distribution using only the input order for scanning. -/
def counter (Q A : Finset α) (xs : List α) : Table A.card :=
  walk counting xs Q.card Q A

theorem counter_correct (hn : xs.Nodup) (hq : Q ⊆ xs.toFinset) (f : Family Q A) (k : ℕ) :
    entry (counter Q A xs) k = (words Q A k).card :=
  congrFun (evaluate_correct hn hq f (le_refl _)) k

end PolyspacePoset
