import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

open scoped BigOperators
namespace SumnerMedianBellman
variable {V : Type*} [DecidableEq V]

/-- A permutation of a finite vertex set, represented as a duplicate-free list. -/
def OrderOf (s : Finset V) (l : List V) : Prop := l.Nodup ∧ l.toFinset = s

def forward (w : V → V → Nat) : List V → Nat
  | [] => 0
  | x :: xs => (∑ y ∈ xs.toFinset, w x y) + forward w xs

/-- Select the first vertex recursively. Tabulating this recurrence by subset
avoids recomputing a subproblem for every history leading to it. -/
def dp (w : V → V → Nat) : Nat → Finset V → Nat
  | 0, _ => 0
  | n+1, s => s.sup fun x => (∑ y ∈ s.erase x, w x y) + dp w n (s.erase x)

theorem order_cons {s : Finset V} {x : V} {xs : List V}
    (h : OrderOf s (x :: xs)) : x ∈ s ∧ OrderOf (s.erase x) xs := by
  unfold OrderOf at *
  obtain ⟨nd, eq⟩ := h
  have hx : x ∉ xs.toFinset := by simpa using (List.nodup_cons.mp nd).1
  have hs : x ∈ s := by rw [← eq]; simp
  have hy : xs.toFinset = s.erase x := by rw [← eq, List.toFinset_cons, Finset.erase_insert hx]
  exact ⟨hs, (List.nodup_cons.mp nd).2, hy⟩

theorem order_extend {s : Finset V} {x : V} {xs : List V}
    (hx : x ∈ s) (h : OrderOf (s.erase x) xs) : OrderOf s (x :: xs) := by
  unfold OrderOf at *
  have hn : x ∉ xs := by
    intro hm
    have hh : x ∈ xs.toFinset := by simpa
    rw [h.2] at hh
    exact Finset.notMem_erase x s hh
  exact ⟨List.nodup_cons.mpr ⟨hn, h.1⟩, by rw [List.toFinset_cons, h.2, Finset.insert_erase hx]⟩

theorem dp_upper (w : V → V → Nat) (fuel : Nat) {s : Finset V} {l : List V}
    (card : s.card ≤ fuel) (h : OrderOf s l) : forward w l ≤ dp w fuel s := by
  induction fuel generalizing s l with
  | zero =>
    have hs : s = ∅ := Finset.card_eq_zero.mp (by omega)
    have hl : l = [] := by simpa [hs] using h.2
    simp [hl, dp, forward]
  | succ k ih =>
    cases l with
    | nil => simp [forward]
    | cons x xs =>
      obtain ⟨hx, hy⟩ := order_cons h
      have hsize := Finset.card_erase_lt_of_mem hx
      have hb := ih (s := s.erase x) (l := xs) (by omega) hy
      simpa only [forward, hy.2, dp] using
        (Finset.le_sup_of_le hx (Nat.add_le_add_left hb (∑ y ∈ s.erase x, w x y)))

theorem dp_attained (w : V → V → Nat) (fuel : Nat) {s : Finset V}
    (card : s.card ≤ fuel) : ∃ l, OrderOf s l ∧ forward w l = dp w fuel s := by
  induction fuel generalizing s with
  | zero =>
    have hs : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    exact ⟨[], by simp [OrderOf], rfl⟩
  | succ k ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup s hs
        (fun x => (∑ y ∈ s.erase x, w x y) + dp w k (s.erase x))
      have hc := Finset.card_erase_lt_of_mem hx
      obtain ⟨xs, ho, hscore⟩ := ih (s := s.erase x) (by omega)
      exact ⟨x :: xs, order_extend hx ho, by rw [forward, ho.2, hscore, dp, hmax]⟩
    · have he := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨[], by simp [OrderOf], by simp [forward, dp]⟩

def isOptimal (w : V → V → Nat) (s : Finset V) (l : List V) : Prop :=
  OrderOf s l ∧ ∀ l', OrderOf s l' → forward w l' ≤ forward w l

theorem reflect_optimal (w : V → V → Nat) (s : Finset V) (l : List V) :
    isOptimal w s l ↔ OrderOf s l ∧ forward w l = dp w s.card s := by
  constructor
  · intro ⟨ho, hh⟩
    obtain ⟨l', ho', h'⟩ := dp_attained w s.card (s := s) (le_refl _)
    exact ⟨ho, Nat.le_antisymm (dp_upper w s.card (le_refl _) ho) (h' ▸ hh l' ho')⟩
  · intro ⟨ho, he⟩
    exact ⟨ho, fun l' h' => he.symm ▸ dp_upper w s.card (le_refl _) h'⟩

/-- A concrete duplicate-free listing and its `List.Perm` class describe
the same orders as the subset interface. -/
theorem order_iff_perm {l ref : List V} (hr : ref.Nodup) :
    OrderOf ref.toFinset l ↔ l.Perm ref := by
  refine ⟨fun h => List.perm_of_nodup_nodup_toFinset_eq h.1 hr h.2, fun h => ?_⟩
  exact ⟨h.nodup_iff.mpr hr, List.toFinset_eq_of_perm _ _ h⟩

theorem forward_snoc (w : V → V → Nat) (l : List V) (x : V)
    (h : l.Nodup) (fresh : x ∉ l) :
    forward w (l ++ [x]) = forward w l + (∑ y ∈ l.toFinset, w y x) := by
  induction l with
  | nil => simp [forward]
  | cons y ys ih =>
    have hY : y ∉ ys.toFinset := by simpa using (List.nodup_cons.mp h).1
    have hX : x ∉ ys := fun hx => fresh (List.mem_cons_of_mem _ hx)
    have h' : forward w (ys ++ [x]) = forward w ys + ∑ z ∈ ys.toFinset, w z x :=
      ih (List.nodup_cons.mp h).2 hX
    have ext : (ys ++ [x]).toFinset = insert x ys.toFinset := by simp
    simp only [List.cons_append, forward, ext, List.toFinset_cons,
      Finset.sum_insert (by simpa using hX : x ∉ ys.toFinset), Finset.sum_insert hY, h']
    omega

theorem forward_reverse (w : V → V → Nat) (l : List V) (h : l.Nodup) :
    forward (fun x y => w y x) l.reverse = forward w l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp h
    rw [List.reverse_cons, forward_snoc _ _ _ (List.nodup_reverse.mpr nd) (by simpa using fresh)]
    rw [List.toFinset_reverse, ih nd, forward, Nat.add_comm]

/-- The leading-set recurrence selects the last vertex of the set. -/
def leading (w : V → V → Nat) (fuel : Nat) (s : Finset V) : Nat :=
  dp (fun x y => w y x) fuel s

theorem leading_succ (w : V → V → Nat) (fuel : Nat) (s : Finset V) :
    leading w (fuel+1) s =
      s.sup (fun x => (∑ y ∈ s.erase x, w y x) + leading w fuel (s.erase x)) := rfl

theorem order_reverse {s : Finset V} {l : List V} (h : OrderOf s l) : OrderOf s l.reverse :=
  ⟨List.nodup_reverse.mpr h.1, List.toFinset_reverse.trans h.2⟩

theorem leading_upper (w : V → V → Nat) (n : Nat) {s : Finset V} {l : List V}
    (hc : s.card ≤ n) (ho : OrderOf s l) : forward w l ≤ leading w n s := by
  simpa only [forward_reverse w l ho.1] using dp_upper (fun x y => w y x) n hc (order_reverse ho)

theorem leading_attained (w : V → V → Nat) (n : Nat) {s : Finset V}
    (hc : s.card ≤ n) : ∃ l, OrderOf s l ∧ forward w l = leading w n s := by
  obtain ⟨r, ho, hh⟩ := dp_attained (fun x y => w y x) n hc
  refine ⟨r.reverse, order_reverse ho, ?_⟩
  exact (forward_reverse (fun x y => w y x) r ho.1).trans hh

theorem reflect_leading (w : V → V → Nat) (s : Finset V) (l : List V) :
    isOptimal w s l ↔ OrderOf s l ∧ forward w l = leading w s.card s := by
  constructor
  · intro ⟨ho, hh⟩
    obtain ⟨l', ho', h'⟩ := leading_attained w s.card (s := s) (le_refl _)
    exact ⟨ho, Nat.le_antisymm (leading_upper w s.card (le_refl _) ho) (h' ▸ hh l' ho')⟩
  · intro ⟨ho, he⟩
    exact ⟨ho, fun l' h' => he.symm ▸ leading_upper w s.card (le_refl _) h'⟩

theorem order_snoc {s : Finset V} {v : V} {l : List V}
    (hs : v ∈ s) (h : OrderOf (s.erase v) l) : OrderOf s (l ++ [v]) := by
  simpa [List.reverse_cons] using order_reverse (order_extend hs (order_reverse h))

/-- The edges of the leading-subset DAG are exactly the maximizing
transitions traversed by optimal orders, with no restriction on weights. -/
theorem optimal_snoc_iff (w : V → V → Nat) {s : Finset V} {v : V} {l : List V}
    (hv : v ∈ s) (h : OrderOf (s.erase v) l) :
    isOptimal w s (l ++ [v]) ↔
      isOptimal w (s.erase v) l ∧
        leading w (s.erase v).card (s.erase v) + (∑ y ∈ s.erase v, w y v) =
          leading w s.card s := by
  have fresh : v ∉ l := by
    intro hm
    have ht : v ∈ l.toFinset := by simpa
    rw [h.2] at ht
    exact Finset.notMem_erase v s ht
  have hw := forward_snoc w l v h.1 fresh
  rw [h.2] at hw
  have hh := order_snoc hv h
  have h₁ := leading_upper w (s.erase v).card (le_refl _) h
  obtain ⟨b, hb, he⟩ := leading_attained w (s.erase v).card
    (s := s.erase v) (le_refl _)
  have freshB : v ∉ b := by
    intro hm
    have ht : v ∈ b.toFinset := by simpa
    rw [hb.2] at ht
    exact Finset.notMem_erase v s ht
  have h₂ := leading_upper w s.card (le_refl _) (order_snoc hv hb)
  rw [forward_snoc w b v hb.1 freshB, hb.2, he] at h₂
  simp only [reflect_leading, hh, h, true_and, hw]
  constructor
  · intro h₃
    constructor <;> omega
  · rintro ⟨h₃, h₄⟩
    rw [h₃, h₄]

#print axioms optimal_snoc_iff

def leadingCheck (w : V → V → Nat) (s : Finset V) (l : List V) : Bool :=
  decide (l.Nodup ∧ l.toFinset = s ∧ forward w l = leading w s.card s)

theorem check_reflect (w : V → V → Nat) (s : Finset V) (l : List V) :
    leadingCheck w s l = true ↔ isOptimal w s l := by
  rw [reflect_leading]
  simp [leadingCheck, OrderOf, and_assoc]

/-- A supplied table has one entry per subset, independent of traversal history. -/
def tableStep (w : V → V → Nat) (entry : Finset V → Nat) (s : Finset V) : Nat :=
  s.sup fun x => (∑ y ∈ s.erase x, w y x) + entry (s.erase x)

def tableCheck (w : V → V → Nat) (bounds : Finset V) (entry : Finset V → Nat) : Bool :=
  decide (∀ s ∈ bounds.powerset, entry s = tableStep w entry s)

theorem table_entry_correct (w : V → V → Nat) (bounds : Finset V)
    (entry : Finset V → Nat) (ok : tableCheck w bounds entry = true)
    (n : Nat) {s : Finset V} (ss : s ⊆ bounds) (size : s.card ≤ n) :
    entry s = leading w n s := by
  have step : ∀ t ∈ bounds.powerset, entry t = tableStep w entry t := by
    simpa [tableCheck] using ok
  induction n generalizing s with
  | zero =>
    have hs := Finset.card_eq_zero.mp (by omega : s.card = 0)
    subst s
    rw [step ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
    simp [tableStep, leading, dp]
  | succ k ih =>
    rw [step s (Finset.mem_powerset.mpr ss), leading_succ]
    apply Finset.sup_congr rfl
    intro x hx
    have hlt := Finset.card_erase_lt_of_mem hx
    have sub : s.erase x ⊆ bounds := (Finset.erase_subset x s).trans ss
    simp only [ih sub (by omega : (s.erase x).card ≤ k)]

/-- A checked table and a score comparison can replace evaluation of the
recursive DP, while retaining exactly the same optimality conclusion. -/
theorem checked_table_order (w : V → V → Nat) (bounds : Finset V)
    (entry : Finset V → Nat) (ok : tableCheck w bounds entry = true)
    {s : Finset V} (ss : s ⊆ bounds) {l : List V} (ho : OrderOf s l) :
    forward w l = entry s ↔ isOptimal w s l := by
  rw [table_entry_correct w bounds entry ok s.card ss (le_refl _), reflect_leading]
  simp only [ho, true_and]

#print axioms checked_table_order

-- A directed triangle, one optimal order, a nonoptimal order, a repeated vertex.
private def cycle3 (a b : Nat) : Nat := if (a + 1) % 3 = b then 1 else 0
example : leadingCheck cycle3 ({0,1,2} : Finset Nat) [0,1,2] = true := by decide
example : leadingCheck cycle3 ({0,1,2} : Finset Nat) [0,2,1] = false := by decide
example : leadingCheck cycle3 ({0,1,2} : Finset Nat) [0,1,1] = false := by decide

example : tableCheck cycle3 ({0,1,2} : Finset Nat) (fun s => leading cycle3 s.card s) = true := by decide
example : tableCheck cycle3 ({0,1,2} : Finset Nat) (fun _ => 0) = false := by decide

#print axioms check_reflect
#print axioms leading_succ
#print axioms order_iff_perm

#print axioms dp_upper
#print axioms dp_attained
#print axioms reflect_optimal
end SumnerMedianBellman
