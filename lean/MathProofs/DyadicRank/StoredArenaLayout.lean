import MathProofs.DyadicRank.StoredArenaCopy

/-! The offset of a bank is the sum of all previous lengths, including
zero lengths. Joining the interval copies recovers exactly the used
prefix. No caller-supplied offsets or padding are needed. -/
noncomputable section
namespace DyadicRank.StoredArena
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {d : Bank} {ws : List ℕ} {k i j : ℕ}

def chunks (d : Bank) : ℕ → List ℕ → List Bank
  | _, [] => []
  | k, w::ws => d.extract k (k+w) :: chunks d (k+w) ws

def join : List Bank → Bank
  | [] => #[]
  | b::bs => b ++ join bs

theorem chunk_sizes (h : k+ws.sum ≤ d.size) :
    (chunks d k ws).map Array.size = ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    rw [List.sum_cons] at h
    rw [chunks,List.map_cons,Array.size_extract_of_le (by omega),ih (by omega),
      Nat.add_sub_cancel_left]

theorem join_chunks (d : Bank) (k : ℕ) (ws : List ℕ) :
    join (chunks d k ws) = d.extract k (k+ws.sum) := by
  induction ws generalizing k with
  | nil => simp [chunks,join]
  | cons w ws ih =>
    rw [chunks,join,ih,Array.extract_append_extract,min_eq_left (Nat.le_add_right k w),
      max_eq_right (Nat.le_add_right (k+w) _),List.sum_cons,Nat.add_assoc]

theorem join_suffix (h : ws.sum ≤ d.size) :
    join (chunks d 0 ws) ++ d.extract ws.sum d.size = d := by
  rw [join_chunks,Nat.zero_add,Array.extract_append_extract,min_eq_left (Nat.zero_le _),
    max_eq_right h,Array.extract_size]

def start (k : ℕ) (ws : List ℕ) (i : ℕ) := k+(ws.take i).sum

theorem chunk_at (d : Bank) (k : ℕ) (hi : i < ws.length) :
    (chunks d k ws)[i]? = some (d.extract (start k ws i) (start k ws i+ws[i])) := by
  induction ws generalizing k i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => simp [chunks,start]
    | succ i =>
      have ht : i < ws.length := by simpa using hi
      simpa only [chunks,List.getElem?_cons_succ,List.getElem_cons_succ,start,
        List.take_succ_cons,List.sum_cons,Nat.add_assoc] using ih (k+w) ht

theorem start_bound (k : ℕ) (ws : List ℕ) (i : ℕ) :
    k ≤ start k ws i ∧ start k ws i ≤ k+ws.sum := by
  have h : (ws.take i).sum + (ws.drop i).sum = ws.sum := by
    rw [← List.sum_append,List.take_append_drop]
  unfold start
  omega

theorem separate (k : ℕ) (h : i < j) (hi : i < ws.length) :
    start k ws i + ws[i] ≤ start k ws j := by
  induction ws generalizing k i j with
  | nil => simp at hi
  | cons w ws ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simpa only [start,List.take_zero,List.sum_nil,Nat.add_zero,List.getElem_cons_zero,
          List.take_succ_cons,List.sum_cons,Nat.add_assoc] using (start_bound (k+w) ws j).1
      | succ i =>
        have ht : i < ws.length := by simpa using hi
        simpa only [start,List.take_succ_cons,List.sum_cons,List.getElem_cons_succ,
          Nat.add_assoc] using ih (k+w) (Nat.lt_of_succ_lt_succ h) ht

theorem end_bound (k : ℕ) (hi : i < ws.length) :
    start k ws i + ws[i] ≤ k+ws.sum :=
  (separate k (Nat.lt_succ_self i) hi).trans (start_bound k ws (i+1)).2

end DyadicRank.StoredArena
