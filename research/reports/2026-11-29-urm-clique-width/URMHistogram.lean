import URMTransitions

namespace URMPortEncoding

/-- Each branch is a distinct annotation choice even if the results agree. -/
inductive Plan (S : Type*) where
  | atom (state : S)
  | choice (l r : Plan S)
  | unary (f : S → S) (child : Plan S)
  | binary (f : S → S → S) (l r : Plan S)

namespace Plan
variable {S : Type*}

/-- Direct sum over derivations, with a terminal payoff. -/
def total : Plan S → (S → ℕ) → ℕ
  | .atom x, g => g x
  | .choice l r, g => l.total g + r.total g
  | .unary f t, g => t.total (fun x => g (f x))
  | .binary f l r, g => l.total (fun x => r.total (fun y => g (f x y)))

variable [Fintype S] [DecidableEq S]

def hist : Plan S → S → ℕ
  | .atom x, z => if x = z then 1 else 0
  | .choice l r, z => l.hist z + r.hist z
  | .unary f t, z => ∑ x, t.hist x * if f x = z then 1 else 0
  | .binary f l r, z => ∑ x, l.hist x * ∑ y, r.hist y * if f x y = z then 1 else 0

theorem aggregate (t : Plan S) (g : S → ℕ) :
    (∑ z, t.hist z * g z) = t.total g := by
  induction t generalizing g with
  | atom x => simp [hist,total,ite_mul]
  | choice l r il ir => simp only [hist,total,add_mul,Finset.sum_add_distrib,il,ir]
  | unary f t ih =>
    simp only [hist,total,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm, ← ih]
    simp [ite_mul, mul_ite]
  | binary f l r il ir =>
    simp only [hist,total,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm, ← il]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.mul_sum, Finset.sum_comm, ← ir]
    simp [ite_mul, mul_ite]

theorem count (t : Plan S) (z : S) :
    t.hist z = t.total (fun x => if x = z then 1 else 0) := by
  rw [← aggregate]
  simp [mul_ite]

end Plan

namespace Machine
variable {L : Type*} [DecidableEq L]

abbrev Program (L : Type*) := Plan (Option (Finset L))

def leaf (i : L) : Program L := .choice (.atom (some ∅)) (.atom (some {i}))

def relabel (f : L → L) (t : Program L) : Program L :=
  .unary (fun s => s.bind (fun u => rename u f)) t

def combine (r : Finset (L × L)) (l t : Program L) : Program L :=
  .binary (fun s v => do fork (← s) (← v) r) l t

def closed [Fintype L] (t : Program L) := t.hist (some ∅)

theorem closed_count [Fintype L] (t : Program L) :
    closed t = t.total (fun x => if x = some ∅ then 1 else 0) :=
  Plan.count _ _

end Machine
end URMPortEncoding
