import MathProofs.DyadicRank.StoredWalkStampPack

/-! Prepend the occurrences read from low addresses to high ones.
A source equal to n marks a permutation entry. For the walk algorithm
its target never enters a neighbor row. -/
namespace DyadicRank.StoredWalk.File
variable {n : Nat}

abbrev Item (n : Nat) := Fin (n+1) × Fin n
abbrev Heads (n : Nat) := Vector (List (Fin n)) n

def empty (n : Nat) : Heads n := Vector.replicate n []

def put (v : Heads n) (x y : Nat) : Heads n :=
  if h : x < n ∧ y < n then v.set x (⟨y,h.2⟩ :: v[x]) h.1 else v

theorem put_read (v : Heads n) (a : Item n) (x : Fin n) :
    (put v a.1.val a.2.val)[x.val] =
      if a.1.val = x.val then a.2 :: v[x.val] else v[x.val] := by
  by_cases e : a.1.val = x.val
  · simp [put, e]
  · by_cases h : a.1.val < n <;> simp [put, h, e]

def select (x : Nat) (xs : List (Item n)) :=
  (xs.filter (fun a => a.1.val == x)).map Prod.snd

theorem no_self (xs : List (Item n)) (hs : ∀ a ∈ xs, a.1.val ≠ a.2.val) (x : Fin n) :
    x ∉ select x.val xs := by
  intro h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  obtain ⟨hin,he⟩ := List.mem_filter.mp ha
  exact hs a hin (eq_of_beq he)

open Stamp

def consume (v : Heads n) : List (Fin n) → State n → State n
  | [], s => { s with starts := s.starts.push s.data.size, writes := s.writes + 1 }
  | x :: xs, s => consume v xs (v[x.val].foldl (visit x) (startRow s))

def squeeze (v : Heads n) :=
  consume v (List.finRange n) ⟨Vector.replicate n 0, #[], #[], 0, n⟩

theorem squeeze_eq (v : Heads n) (N : Graph n) (hv : ∀ x : Fin n, v[x.val] = (N x).reverse) :
    squeeze v = compact N := by
  have he (xs : List (Fin n)) (s : State n) : consume v xs s = pack N xs s := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih => rw [consume, pack, hv, ih]; rfl
  exact he _ _

end DyadicRank.StoredWalk.File
