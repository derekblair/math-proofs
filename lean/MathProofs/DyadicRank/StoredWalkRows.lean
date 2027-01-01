import Init

/-! Normalize outgoing rows before walking. Endpoints are original vertex
numbers. A pair in a scan records the middle and the last vertex. -/
namespace DyadicRank.StoredWalk
variable {n : Nat}

abbrev Graph (n : Nat) := Fin n → List (Fin n)
abbrev Hit (n : Nat) := Fin n × Fin n

def unique {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | u :: us => if u ∈ us then unique us else u :: unique us

theorem mem_unique {α : Type} [DecidableEq α] (x : α) (us : List α) :
    x ∈ unique us ↔ x ∈ us := by
  induction us with
  | nil => simp [unique]
  | cons u us ih =>
    rw [unique]
    split
    · rename_i hu
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ hu) id⟩
    · simp only [List.mem_cons, ih]

theorem unique_nodup {α : Type} [DecidableEq α] (us : List α) : (unique us).Nodup := by
  induction us with
  | nil => exact .nil
  | cons u us ih =>
    rw [unique]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨fun h => by simp_all only [mem_unique], ih⟩

def row (N : Graph n) (x : Fin n) := unique (N x)

def scan (N : Graph n) (x : Fin n) :=
  (row N x).flatMap fun z => (row N z).map fun y => (z, y)

def hits (N : Graph n) (x : Fin n) :=
  (scan N x).filter fun a => a.2 != x

theorem mem_hits (N : Graph n) (x z y : Fin n) :
    (z, y) ∈ hits N x ↔ z ∈ N x ∧ y ∈ N z ∧ y ≠ x := by
  simp [hits, scan, row, mem_unique, and_assoc, and_left_comm, and_comm]

theorem scan_size (N : Graph n) (x : Fin n) :
    (scan N x).length = ((row N x).map fun z => (row N z).length).sum := by
  simp [scan, List.length_flatMap]

theorem hits_le (N : Graph n) (x : Fin n) : (hits N x).length ≤ (scan N x).length :=
  List.length_filter_le ..

end DyadicRank.StoredWalk
