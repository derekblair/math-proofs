import MathProofs.Kirkman27.Cover

namespace Kirkman27

def low (n : Nat) := one n - 1

def field (n t i : Nat) := (t >>> (n*i)) % (one n)

/-- Sum by bitwise union. -/
def gather (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => gather f n ||| f n

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => allBelow f n && f n

theorem allBelow_get {f : Nat → Bool} {n : Nat} (h : allBelow f n = true)
    (i : Nat) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h'
    · exact h.2
    · exact ih h.1 h'

theorem hit_low {n i : Nat} : Hit (low n) i ↔ i < n := by
  simp [Hit, low, one, Nat.shiftLeft_eq]

/-- A sparse row has r column numbers, seven bits each. -/
def incidence (r t : Nat) (f : Nat → Nat) :=
  gather (fun j => f (field 7 t j)) r

def mask (r t : Nat) := incidence r t one

/-- Transpose a list of rows, storing one bit per row in each column. -/
def columns (n r : Nat) (rows : Nat → Nat) :=
  gather (fun i => incidence r (rows i) (fun x => one (i+n*x))) n

/- Force an arithmetic index to a constructor before looking up the row. -/
def fetch (f : Nat → Nat) (i : Nat) := Nat.casesOn (motive := fun _ => Nat) (i+1) 0 f

@[simp] theorem fetch_eq (f : Nat → Nat) (i : Nat) : fetch f i = f i := rfl

def matrix (n r width : Nat) (rows : Nat → Nat) : Board :=
  let col := field n (columns n r rows)
  ⟨width, fetch col, fetch (fun i => incidence r (rows i) col), low n⟩

def triple (a b c : Nat) := a + 128*b + 16384*c

namespace Cyclic

/-- A seed encodes a translate {0,x,y}. -/
def block (seeds i : Nat) : Nat :=
  let p := if i < 9 then 9+32*18 else field 10 seeds ((i-9)/27)
  let k := if i < 9 then i else (i-9)%27
  triple k ((k+p%32)%27) ((k+p/32)%27)

def points (seeds : Nat) := matrix 117 3 27 (block seeds)

structure Index where
  n : Nat
  rows : Nat

def Index.row (t : Index) := field 63 t.rows

def Index.find (t : Index) (s i : Nat) : Bool :=
  i < t.n && mask 9 (t.row i) == s

/-- A completeness statement about *every* parallel class of the development. -/
def Complete (seeds : Nat) (t : Index) :=
  ∀ s, Cover (points seeds) s → ∃ i, t.find s i = true

end Cyclic
end Kirkman27
