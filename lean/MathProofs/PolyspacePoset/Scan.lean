import MathProofs.PolyspacePoset.Cut

/-! A depth-first subset scan. Only the specification uses a powerset.
The accumulator can be a whole vector, so one visit updates all entries. -/

namespace PolyspacePoset

open Finset

variable {α β : Type*} [DecidableEq α]

def scan (step : Finset α → β → β) : List α → Finset α → β → β
  | [], S, b => step S b
  | x :: xs, S, b => scan step xs (insert x S) (scan step xs S b)

theorem scan_sum {Q : Finset α} (step : Finset α → β → β) (view : β → ℕ) (cost : Finset α → ℕ)
    (hs : ∀ S, S ⊆ Q → ∀ b, view (step S b) = view b + cost S)
    (xs : List α) (hn : xs.Nodup) (hq : xs.toFinset ⊆ Q)
    (S : Finset α) (hS : S ⊆ Q) (b : β) :
    view (scan step xs S b) =
      view b + ∑ L ∈ xs.toFinset.powerset, cost (S ∪ L) := by
  induction xs generalizing S b with
  | nil => simp [scan,hs S hS]
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,insert_subset_iff] at hq
    have fresh (L) (h : L ∈ xs.toFinset.powerset) : x ∉ L :=
      fun e => hx (List.mem_toFinset.mp (mem_powerset.mp h e))
    have dis : Disjoint xs.toFinset.powerset (xs.toFinset.powerset.image (insert x)) := by
      apply disjoint_left.mpr
      intro L h h'
      obtain ⟨T,_,rfl⟩ := mem_image.mp h'
      exact fresh _ h (mem_insert_self ..)
    have inj : Set.InjOn (insert x) (xs.toFinset.powerset : Set (Finset α)) := by
      intro L h T ht e
      have eq := congrArg (fun U : Finset α => U.erase x) e
      simpa only [erase_insert (fresh L h), erase_insert (fresh T ht)] using eq
    rw [scan, ih hn hq.2 _ (insert_subset hq.1 hS), ih hn hq.2 S hS,
      List.toFinset_cons, powerset_insert, sum_union dis,
      sum_image inj, Nat.add_assoc]
    simp only [insert_union, union_insert]

variable [PartialOrder α] [DecidableLT α]

def test (Q : Finset α) (d : ℕ) (L : Finset α) : Prop :=
  L.card = d ∧ ∀ x ∈ L, ∀ y ∈ Q, y < x → y ∈ L

instance (Q : Finset α) (d : ℕ) (L : Finset α) : Decidable (test Q d L) := by
  unfold test
  infer_instance

/-- Filter the input enumeration down to this core before branching. -/
def sweep (xs : List α) (Q : Finset α) (d : ℕ) (step : Finset α → β → β) (b : β) : β :=
  scan (fun L s => if test Q d L then step L s else s)
    (xs.filter (· ∈ Q)) ∅ b

theorem sweep_sum {xs : List α} {Q : Finset α} {d : ℕ}
    (hn : xs.Nodup) (hq : Q ⊆ xs.toFinset)
    (step : Finset α → β → β) (view : β → ℕ) (cost : Finset α → ℕ)
    (hs : ∀ L, Ideal Q L d → ∀ b, view (step L b) = view b + cost L) (b : β) :
    view (sweep xs Q d step b) = view b + ∑ L ∈ ideals Q d, cost L := by
  let ys := xs.filter (· ∈ Q)
  have sub : ys.toFinset = Q := by
    ext x
    simp [ys]
    exact fun e => List.mem_toFinset.mp (hq e)
  let g := fun L s => if test Q d L then step L s else s
  have inc (L : Finset α) (hl : L ⊆ Q) (s : β) :
      view (g L s) = view s + (if test Q d L then cost L else 0) := by
    by_cases ht : test Q d L
    · simp [g,ht,hs L ⟨hl,ht.1,ht.2⟩]
    · simp [g,ht]
  change view (scan g ys ∅ b) = _
  rw [scan_sum g view _ inc ys (hn.filter _) sub.le ∅ (empty_subset _) b, sub]
  simp only [empty_union, ← sum_filter, ideals, powersetCard_eq_filter, filter_filter, test]

end PolyspacePoset
