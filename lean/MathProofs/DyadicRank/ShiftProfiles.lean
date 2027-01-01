import MathProofs.DyadicRank.PinnedRoles
import MathProofs.DyadicRank.ShiftSolver
import MathProofs.DyadicRank.MomentQuery

/-! Obtain the signed injection profile by repeated dyadic queries.
Each role and vertex pays a full solve, including setup. The sum
of the charges excludes building the masked rows and writing outputs. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Sieve
open Sieve.Pinned (Rows Role pin)
variable {n p r : ℕ}

def rowQuery (o : Order (Fin n)) (M α : ℕ) (w : Rows n p) : StoreQuery o :=
  fun q h t =>
    letI : Fact q.Prime := ⟨h⟩
    MomentGrid.injectAt (WordSieve.bits n M p) M α o t
      (w (.inl false)) (w (.inl true)) (fun i => w (.inr i))

def rowLimit (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (r M p : ℕ) :=
  shiftBudget σ A α o N r M p
    (MomentGrid.injectBound n (depth o) (WordSieve.bits n M p) M α r p)

theorem rowQuery_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) :
    (∀ old, solveShift σ A α o N hr hp M p (rowQuery o M α w) old = Pinned.total N w) ∧
      shiftCharge σ A α o N M p (rowQuery o M α w) ≤ rowLimit σ A α o N r M p := by
  have hl := hw (.inl false)
  have hr' := hw (.inl true)
  have hi := fun i : Fin p => hw (.inr i)
  have hb := WordSieve.radius o N hn M _ _ _ hm hl hr' hi
  rw [Fintype.card_fin] at hb
  unfold rowLimit
  apply solveShift_spec σ A α o N hr hp M p _ _ _ hb
  intro q h hq t ht he
  let : Fact q.Prime := ⟨h⟩
  exact MomentGrid.injectAt_spec (o := o) _ M α hq t ht hp he _ _ _ hl hr' hi

def profileAt (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M : ℕ) (w : Rows n p) (s : Role p) (a : Fin n) (old : BankWord n M p) :=
  solveShift σ A α o N hr hp M p (rowQuery o M α (pin w s a)) old

theorem profileAt_eq (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (s : Role p) (a : Fin n) (old : BankWord n M p) :
    profileAt σ A α o N hr hp M w s a old = Pinned.entry N w s a :=
  ((rowQuery_spec σ A α o N hr hp hn M _ hm (Pinned.small_pin hw s a)).1 old).trans
    (Pinned.pin_eq o N hn w hm hw s a)

theorem profileAt_sum (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (s : Role p) (old : Fin n → BankWord n M p) :
    ∑ a, profileAt σ A α o N hr hp M w s a (old a) = Pinned.total N w := by
  simp only [profileAt_eq σ A α o N hr hp hn M w hm hw,Pinned.sum_entry o N hn w hm hw]

def profileCharge (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M : ℕ) (w : Rows n p) :=
  ∑ s : Role p, ∑ a : Fin n, shiftCharge σ A α o N M p (rowQuery o M α (pin w s a))

theorem profileCharge_le (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) :
    profileCharge σ A α o N M w ≤ (2+p)*n*rowLimit σ A α o N r M p := by
  calc
    _ ≤ ∑ _s : Role p, ∑ _a : Fin n, rowLimit σ A α o N r M p :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ =>
        (rowQuery_spec σ A α o N hr hp hn M _ hm (Pinned.small_pin hw s a)).2
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,Role,
        Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,Nat.mul_assoc]

end DyadicRank.Cache.Slots.Deferred.Direct
