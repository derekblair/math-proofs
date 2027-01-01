import MathProofs.DyadicRank.StoredOrderCollect

/-! After sorting, emit the first copy of each target. The threshold
is a natural number in the loop state. It can reach the word modulus
after the largest target and is never stored in a target word. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw

def piece (p j : ℕ) : List ℕ := if p ≤ j then [j] else []

def sift : ℕ → List ℕ → List ℕ
  | _, [] => []
  | p, j :: js => piece p j ++ sift (max p (j+1)) js

theorem piece_le (p j : ℕ) : (piece p j).length ≤ 1 := by
  unfold piece
  split <;> simp

theorem sift_le (p : ℕ) (js : List ℕ) : (sift p js).length ≤ js.length := by
  induction js generalizing p with
  | nil => exact le_rfl
  | cons j js ih =>
    rw [sift,List.length_append,List.length_cons]
    exact (Nat.add_le_add (piece_le p j) (ih _)).trans_eq (Nat.add_comm ..)

theorem mem_sift {js : List ℕ} (hs : js.Pairwise (· ≤ ·)) (p k : ℕ) :
    k ∈ sift p js ↔ k ∈ js ∧ p ≤ k := by
  induction js generalizing p with
  | nil => simp [sift]
  | cons j js ih =>
    obtain ⟨hj,ht⟩ := List.pairwise_cons.mp hs
    rw [sift,List.mem_append,ih ht,List.mem_cons,max_le_iff]
    have he : k ∈ piece p j ↔ k = j ∧ p ≤ k := by
      by_cases h : p ≤ j <;> simp [piece,h] <;> omega
    rw [he]
    constructor
    · rintro (⟨e,h⟩|⟨hk,h,_⟩)
      · exact ⟨.inl e,h⟩
      · exact ⟨.inr hk,h⟩
    · rintro ⟨e|hk,h⟩
      · exact .inl ⟨e,h⟩
      · by_cases e : k = j
        · exact .inl ⟨e,h⟩
        · have := hj k hk
          exact .inr ⟨hk,h,by omega⟩

theorem sift_nodup {js : List ℕ} (hs : js.Pairwise (· ≤ ·)) (p : ℕ) :
    (sift p js).Nodup := by
  induction js generalizing p with
  | nil => exact List.nodup_nil
  | cons j js ih =>
    have ht := (List.pairwise_cons.mp hs).2
    rw [sift,piece]
    split
    · apply List.nodup_cons.mpr
      exact ⟨fun h => by have := (mem_sift ht _ j).mp h; omega,ih ht _⟩
    · exact ih ht _

def clean (js : List ℕ) := sift 0 (orderedKeys js)

def compact (N : Rows) : Rows := fun x => clean (N x)

theorem clean_le (js : List ℕ) : (clean js).length ≤ js.length :=
  (sift_le 0 _).trans_eq (List.length_mergeSort _)

theorem clean_mem (js : List ℕ) (k : ℕ) : k ∈ clean js ↔ k ∈ js := by
  have hs : (orderedKeys js).Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort' (r := (· ≤ ·)) js
  rw [clean,mem_sift hs,orderedKeys,(List.mergeSort_perm ..).mem_iff,and_iff_left (Nat.zero_le _)]

theorem compact_simple (N : Rows) (xs : List ℕ) : simple (compact N) xs :=
  fun x _ => sift_nodup (List.pairwise_mergeSort' (r := (· ≤ ·)) (N x)) 0

theorem compact_volume (N : Rows) (xs : List ℕ) : volume (compact N) xs ≤ volume N xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact Nat.add_le_add (clean_le (N x)) ih

theorem compact_panel (K : Type) [Zero K] [One K] (n : ℕ) (N : Rows) (t : Shore)
    (xs : List ℕ) : panel K n (compact N) t xs = panel K n N t xs := by
  have hs (x : ℕ) : supports n (compact N) t x = supports n N t x := by
    ext j
    rw [supports,supports,Finset.mem_filter,Finset.mem_filter,hit,hit,compact,clean_mem]
  simp only [panel,hs]

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw
