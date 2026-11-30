import Lean

namespace SheehanIntervalObstruction

/-- Delete the smallest remaining list entry together with a chosen partner.
On a duplicate-free vertex list this is exactly a perfect matching. -/
inductive Matching (edge : Nat → Nat → Bool) : List Nat → Prop where
  | empty : Matching edge []
  | pair {u v : Nat} {xs : List Nat} :
      v ∈ xs → edge u v = true → Matching edge (xs.filter (· != v)) →
      Matching edge (u :: xs)

def search (edge : Nat → Nat → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | f+1, u :: xs => xs.any (fun v => edge u v && search edge f (xs.filter (· != v)))

theorem search_iff (edge : Nat → Nat → Bool) (f : Nat) (xs : List Nat)
    (h : xs.length ≤ f) : search edge f xs = true ↔ Matching edge xs := by
  induction f generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨fun _ => .empty, fun _ => rfl⟩
    | cons _ _ => simp at h
  | succ f ih =>
    cases xs with
    | nil => exact ⟨fun _ => .empty, fun _ => rfl⟩
    | cons u xs =>
      have hxs : xs.length ≤ f := Nat.le_of_succ_le_succ h
      have ht (v : Nat) : (xs.filter (· != v)).length ≤ f :=
        Nat.le_trans (List.length_filter_le (· != v) xs) hxs
      simp only [search, List.any_eq_true, Bool.and_eq_true]
      constructor
      · rintro ⟨v, hv, he, hr⟩
        exact .pair hv he ((ih _ (ht v)).mp hr)
      · intro hm
        cases hm with
        | pair hv he hr =>
          exact ⟨_, hv, he, (ih _ (ht _)).mpr hr⟩

def cycleEdges (xs : List Nat) : List (Nat × Nat) :=
  xs.zip (xs.drop 1 ++ xs.take 1)

def factor : List (Nat × Nat) :=
  cycleEdges [0, 2, 4] ++ cycleEdges [6, 8, 10] ++ cycleEdges [3, 9, 5, 1, 7, 11]

def edge (u v : Nat) : Bool :=
  factor.any (fun (i,j) => (u == i && v == j) || (u == j && v == i))

def interval (s len : Nat) : List Nat :=
  (List.range len).map (fun k => (s+k)%12)

def exactSweep : Bool :=
  (List.range 12).all fun s =>
    (List.range 12).all fun l =>
      !(search edge 12 (interval s (l+1)))

theorem sweep : exactSweep = true := by decide +kernel

theorem no_matchable_nonempty_interval (s len : Nat) (hs : s < 12) (h0 : 1 ≤ len)
    (hl : len ≤ 12) : ¬ Matching edge (interval s len) := by
  intro ha
  have hd : (interval s len).length ≤ 12 := by simpa [interval] using hl
  have run := (search_iff edge 12 _ hd).mpr ha
  have i := List.all_eq_true.mp sweep s (List.mem_range.mpr hs)
  have m := List.all_eq_true.mp i (len-1) (List.mem_range.mpr (by omega))
  have e : len-1+1 = len := by omega
  rw [e, run] at m
  contradiction

#print axioms no_matchable_nonempty_interval

end SheehanIntervalObstruction
