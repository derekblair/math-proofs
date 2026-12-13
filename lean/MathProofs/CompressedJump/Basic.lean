import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Dedup
import Mathlib.Order.Basic

/-!
# Type words of chain substitutions

The j-th copy of a letter denotes the j-th element of that chain. A later
letter may never be strictly below an earlier one. Thus on legal words a
forward non-comparison is precisely an incomparable adjacency. A preceding
letter is carried separately so that cutting a word never loses a bridge.
-/
namespace CompressedJump

variable {α : Type*} [PartialOrder α]

def Legal (w : List α) : Prop := w.Pairwise (fun a b => ¬ b < a)

@[simp] theorem legal_cons {a : α} {w : List α} :
    Legal (a :: w) ↔ (∀ b ∈ w, ¬ b < a) ∧ Legal w := List.pairwise_cons

@[simp] theorem legal_nil : Legal ([] : List α) := List.Pairwise.nil

theorem legal_append {u v : List α} :
    Legal (u ++ v) ↔ Legal u ∧ Legal v ∧ ∀ x ∈ u, ∀ y ∈ v, ¬ y < x :=
  List.pairwise_append

theorem Legal.sub {u v : List α} (h : Legal v) (s : u.Sublist v) : Legal u :=
  List.Pairwise.sublist s h

theorem legal_prepend {x : α} {u v : List α}
    (h : Legal (x :: u)) (e : v.Perm u) (hv : Legal v) : Legal (x :: v) :=
  legal_cons.mpr ⟨fun b hb => (legal_cons.mp h).1 b (e.subset hb), hv⟩

variable [DecidableLE α]

def edge : Option α → α → Nat
  | none, _ => 0
  | some x, y => if x ≤ y then 0 else 1

def score : Option α → List α → Nat
  | _, [] => 0
  | p, x :: xs => edge p x + score (some x) xs

abbrev jumps (w : List α) := score none w

@[simp] theorem edge_self (x : α) : edge (some x) x = 0 := by simp [edge]
@[simp] theorem score_nil (p : Option α) : score p [] = 0 := rfl
@[simp] theorem score_cons (p : Option α) (x : α) (xs : List α) :
    score p (x :: xs) = edge p x + score (some x) xs := rfl

theorem edge_le (p : Option α) (x : α) : edge p x ≤ 1 := by
  cases p <;> simp [edge]
  split <;> omega

theorem score_le_length (p : Option α) (w : List α) : score p w ≤ w.length := by
  induction w generalizing p with
  | nil => simp
  | cons x xs ih =>
    simp only [score_cons, List.length_cons]
    have := ih (some x)
    have := edge_le p x
    omega

theorem jumps_le (p : Option α) (w : List α) : jumps w ≤ score p w := by
  cases w <;> simp [jumps, edge]

/-- The triangle inequality is precisely where transitivity is needed. -/
theorem edge_triangle (p : Option α) (x y : α) :
    edge p y ≤ edge p x + edge (some x) y := by
  cases p with
  | none => exact Nat.zero_le _
  | some a =>
    simp only [edge]
    by_cases i : a ≤ x
    · by_cases j : x ≤ y
      · simp [i.trans j]
      · rw [ite_eq_right j]; split_ifs <;> omega
    · rw [ite_eq_right i]; split_ifs <;> omega

theorem delete_le (p : Option α) (x : α) (w : List α) :
    score p w ≤ score p (x :: w) := by
  cases w with
  | nil => simp
  | cons y ys =>
    simp only [score_cons]
    have := edge_triangle p x y
    omega

theorem sublist_le {u v : List α} (s : u.Sublist v) (p : Option α) :
    score p u ≤ score p v := by
  induction s generalizing p with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => exact (ih p).trans (delete_le p x _)
  | cons_cons x _ ih => exact Nat.add_le_add_left (ih (some x)) _

/-- The endpoint after reading a word, retaining the incoming label on empty input. -/
def last : Option α → List α → Option α
  | p, [] => p
  | _, x :: xs => last (some x) xs

theorem score_append (p : Option α) (u v : List α) :
    score p (u ++ v) = score p u + score (last p u) v := by
  induction u generalizing p with
  | nil => simp [last]
  | cons x xs ih => simp [ih, last, Nat.add_assoc]

omit [PartialOrder α] [DecidableLE α] in
theorem last_append (p : Option α) (u v : List α) :
    last p (u ++ v) = last (last p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons x xs ih => exact ih (some x)

def inflate (L : α → Nat) (u : List α) := u.flatMap fun x => List.replicate (L x) x

omit [PartialOrder α] [DecidableLE α] in
theorem mem_inflate {L : α → Nat} {x : α} {u : List α} (h : x ∈ inflate L u) :
    x ∈ u := by
  obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp h
  exact (List.mem_replicate.mp he).2.symm ▸ ha

omit [DecidableLE α] in
theorem inflate_legal (L : α → Nat) {u : List α} (h : Legal u) : Legal (inflate L u) := by
  induction u with
  | nil => exact legal_nil
  | cons a u ih =>
    rw [inflate, List.flatMap_cons, legal_append]
    obtain ⟨ha, hu⟩ := legal_cons.mp h
    refine ⟨?_, ih hu, ?_⟩
    · generalize L a = n
      induction n with
      | zero => exact legal_nil
      | succ n hn =>
        rw [List.replicate_succ, legal_cons]
        exact ⟨fun b hb => by rw [(List.mem_replicate.mp hb).2]; exact lt_irrefl _, hn⟩
    · intro b hb c hc
      rw [(List.mem_replicate.mp hb).2]
      exact ha _ (mem_inflate hc)

theorem repeated (p : Option α) (a : α) (n : Nat) (w : List α) :
    score p (List.replicate (n+1) a ++ w) = score p (a :: w) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, score_cons, ih]; simp

theorem inflate_score (L : α → Nat) (u : List α) (pos : ∀ a ∈ u, 0 < L a)
    (p : Option α) : score p (inflate L u) = score p u := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih =>
    change score p (List.replicate (L a) a ++ inflate L u) = _
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (pos a (by simp)))
    rw [hn, repeated, score_cons, ih (fun x hx => pos x (by simp [hx])), score_cons]

variable [DecidableEq α]

omit [PartialOrder α] [DecidableLE α] in
theorem inflate_count (L : α → Nat) (u : List α) (a : α) :
    (inflate L u).count a = u.count a * L a := by
  induction u with
  | nil => simp [inflate]
  | cons x xs ih =>
    change (List.replicate (L x) x ++ inflate L xs).count a = _
    rw [List.count_append, List.count_replicate, ih, List.count_cons]
    by_cases eq : x = a
    · subst x; simp [Nat.add_mul, Nat.add_comm]
    · simp [eq]

def Fits (L : α → Nat) (w : List α) : Prop := Legal w ∧ ∀ a, w.count a = L a

/-- Minima are unchanged by arbitrary positive chain lengths. The statement
uses feasibility below each threshold, including the empty quotient. -/
theorem minimum_iff (L : α → Nat) (pos : ∀ a, 0 < L a) (t : Nat) :
    (∃ w, Fits L w ∧ jumps w ≤ t) ↔
    ∃ u : List α, Legal u ∧ u.Nodup ∧ (∀ a, a ∈ u) ∧ jumps u ≤ t := by
  constructor
  · rintro ⟨w, ⟨hw, hc⟩, ht⟩
    exact ⟨w.dedup, hw.sub (List.dedup_sublist _), List.nodup_dedup _,
      fun a => List.mem_dedup.mpr (List.count_pos_iff.mp (by rw [hc]; exact pos a)),
      (sublist_le (List.dedup_sublist _) none).trans ht⟩
  · rintro ⟨u, hu, nd, ha, ht⟩
    refine ⟨inflate L u, ⟨inflate_legal L hu, fun a => ?_⟩, ?_⟩
    · rw [inflate_count, nd.count_of_mem (ha a), Nat.one_mul]
    · unfold jumps; rw [inflate_score L u (fun a _ => pos a)]; exact ht

/-- Group the remaining labels into one block per type in last-occurrence order. -/
theorem grouped {w : List α} (h : Legal w) (p : Option α) :
    ∃ v, Legal v ∧ v.Perm w ∧ score p v ≤ w.dedup.length := by
  let L := fun a => w.count a
  refine ⟨inflate L w.dedup, inflate_legal _ (h.sub (List.dedup_sublist _)),
    List.perm_iff_count.mpr ?_, ?_⟩
  · intro a
    rw [inflate_count]
    by_cases ha : a ∈ w
    · rw [(List.nodup_dedup _).count_of_mem (List.mem_dedup.mpr ha), Nat.one_mul]
    · simp [L, List.count_eq_zero_of_not_mem ha]
  · rw [inflate_score L _ (fun _ hm => List.count_pos_iff.mpr (List.mem_dedup.mp hm))]
    exact score_le_length _ _

end CompressedJump
