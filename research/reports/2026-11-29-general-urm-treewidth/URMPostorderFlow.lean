import Init

/-!
A bounded cut decision on a directed multigraph. Store one pair for
each unit of capacity. Reversing an occurrence moves a unit into the
reverse residual capacity, including when that pair was itself reversed.
No identification of parallel or antiparallel arcs is required.
-/
namespace URMSeparator.Flow

variable {α : Type}

def capacity (es : List (α × α)) (p : α → Bool) : Nat :=
  (es.filter fun e => p e.1 && !(p e.2)).length

/-- Conservation tested on every side, even sides containing both
endpoints or neither. The residual keeps its original total size. -/
structure Push (es : List (α × α)) (s x : α) (rs : List (α × α)) : Prop where
  size : rs.length = es.length
  change : ∀ p : α → Bool,
    capacity es p + (p x).toNat = capacity rs p + (p s).toNat

variable [DecidableEq α]

def flip (rs : List (α × α)) (e : α × α) :=
  (e.2,e.1) :: rs.erase e

theorem Push.extend {es rs : List (α × α)} {s : α} {e : α × α}
    (h : Push es s e.1 rs) (m : e ∈ rs) : Push es s e.2 (flip rs e) := by
  have perm := List.perm_cons_erase m
  constructor
  · exact perm.length_eq.symm.trans h.size
  intro p
  have same : capacity rs p = capacity (e :: rs.erase e) p :=
    (perm.filter _).length_eq
  have eq := h.change p
  rw [same] at eq
  cases a : p e.1 <;> cases b : p e.2 <;>
    simp [capacity,flip,a,b] at eq ⊢ <;> omega

/-- Discover one vertex across the frontier at a time. The table
records the residual obtained by following the discovery path to x.
Only the entry for the target is needed after a successful search. -/
def explore (t : α) : Nat → List (α × α) → List α → (α → List (α × α)) →
    List α ⊕ List (α × α)
  | 0, _, xs, table => if t ∈ xs then .inr (table t) else .inl xs
  | n+1, todo, xs, table =>
    if t ∈ xs then .inr (table t) else
    match todo.find? (fun e => decide (e.1 ∈ xs ∧ e.2 ∉ xs)) with
    | none => .inl xs
    | some e => explore t n (todo.erase e) (e.2 :: xs)
        (fun y => if y = e.2 then flip (table e.1) e else table y)

def augment (es : List (α × α)) (s t : α) :=
  explore t es.length es [s] (fun _ => es)

def Outcome (es : List (α × α)) (s t : α) : List α ⊕ List (α × α) → Prop
  | .inl xs => s ∈ xs ∧ t ∉ xs ∧ capacity es (fun v => decide (v ∈ xs)) = 0
  | .inr rs => Push es s t rs

private theorem closed {es : List (α × α)} {xs : List α}
    (h : ∀ e ∈ es, ¬(e.1 ∈ xs ∧ e.2 ∉ xs)) :
    capacity es (fun v => decide (v ∈ xs)) = 0 := by
  unfold capacity
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  simpa only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] using h

private theorem explore_spec {es todo : List (α × α)} {s t : α}
    {xs : List α} {table : α → List (α × α)} (n : Nat)
    (fuel : todo.length ≤ n) (start : s ∈ xs) (sub : todo ⊆ es)
    (live : ∀ e ∈ es, e.2 ∉ xs → e ∈ todo ∧ ∀ x ∈ xs, e ∈ table x)
    (paths : ∀ x ∈ xs, Push es s x (table x)) :
    Outcome es s t (explore t n todo xs table) := by
  induction n generalizing todo xs table with
  | zero =>
    rw [explore]
    split
    · exact paths _ ‹_›
    · refine ⟨start,‹_›,closed ?_⟩
      intro e he hit
      have mem := (live e he hit.2).1
      have nil : todo = [] := List.length_eq_zero_iff.mp (by omega)
      simp [nil] at mem
  | succ n ih =>
    rw [explore]
    split
    · exact paths _ ‹_›
    split
    · rename_i miss
      refine ⟨start,‹_›,closed ?_⟩
      intro e he hit
      exact List.find?_eq_none.mp miss e (live e he hit.2).1 (decide_eq_true hit)
    · rename_i e hit
      have mem := List.mem_of_find?_eq_some hit
      have pair : e.1 ∈ xs ∧ e.2 ∉ xs := by simpa using List.find?_some hit
      have ready := (live e (sub mem) pair.2).2 _ pair.1
      refine ih ?_ (List.mem_cons_of_mem _ start)
        (fun _ m => sub (List.mem_of_mem_erase m)) ?_ ?_
      · rw [List.length_erase_of_mem mem]; omega
      · intro f hf fresh
        simp only [List.mem_cons,not_or] at fresh
        have ne : f ≠ e := fun eq => fresh.1 (congrArg Prod.snd eq)
        obtain ⟨old,all⟩ := live f hf fresh.2
        refine ⟨(List.mem_erase_of_ne ne).mpr old,?_⟩
        intro y hy
        split
        · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne ne).mpr (all _ pair.1))
        · exact all y ((List.mem_cons.mp hy).resolve_left ‹_›)
      · intro y hy
        split
        · subst y; exact (paths _ pair.1).extend ready
        · exact paths _ ((List.mem_cons.mp hy).resolve_left ‹_›)

theorem augment_spec (es : List (α × α)) (s t : α) :
    Outcome es s t (augment es s t) := by
  apply explore_spec _ (Nat.le_refl _) List.mem_cons_self (fun _ m => m)
  · exact fun e m _ => ⟨m,fun _ _ => m⟩
  · intro x hx
    have eq := List.mem_singleton.mp hx
    subst x
    exact ⟨rfl,fun _ => rfl⟩

/-- At budget zero we still search once, to distinguish an already
disconnected sink from a path certifying a positive cut minimum. -/
def decideCut (es : List (α × α)) (s t : α) (r : Nat) : Option (List α) :=
  match augment es s t with
  | .inl xs => some xs
  | .inr rs =>
    match r with
    | 0 => none
    | n+1 => decideCut rs s t n

omit [DecidableEq α] in
theorem Push.drop {es rs : List (α × α)} {s t : α} (h : Push es s t rs)
    {p : α → Bool} (hs : p s = true) (ht : p t = false) :
    capacity es p = capacity rs p + 1 := by
  simpa [hs,ht] using h.change p

variable {es : List (α × α)} {s t : α} {r : Nat} {xs : List α}

theorem minimum (h : decideCut es s t r = some xs) :
    s ∈ xs ∧ t ∉ xs ∧ capacity es (fun v => decide (v ∈ xs)) ≤ r ∧
      ∀ p : α → Bool, p s = true → p t = false →
        capacity es (fun v => decide (v ∈ xs)) ≤ capacity es p := by
  induction r generalizing es with
  | _ =>
    have out := augment_spec es s t
    rw [decideCut] at h
    cases e : augment es s t with
    | inl ys =>
      rw [e] at h out
      cases h
      obtain ⟨a,b,c⟩ := out
      rw [c]; exact ⟨a,b,Nat.zero_le _,fun _ _ _ => Nat.zero_le _⟩
    | inr rs =>
      rw [e] at h out
      first
      | contradiction
      | rename_i n ih
        obtain ⟨a,b,c,d⟩ := ih h
        have push : Push es s t rs := out
        rw [push.drop (p := fun v => decide (v ∈ xs)) (by simp [a]) (by simp [b])]
        refine ⟨a,b,Nat.succ_le_succ c,?_⟩
        intro p hs ht
        rw [push.drop hs ht]
        exact Nat.succ_le_succ (d p hs ht)

theorem found (h : decideCut es s t r = some xs) :
    s ∈ xs ∧ t ∉ xs ∧ capacity es (fun v => decide (v ∈ xs)) ≤ r := by
  obtain ⟨a,b,c,_⟩ := minimum h
  exact ⟨a,b,c⟩

theorem failed (h : decideCut es s t r = none) (p : α → Bool)
    (hs : p s = true) (ht : p t = false) : r < capacity es p := by
  induction r generalizing es with
  | _ =>
    have out := augment_spec es s t
    rw [decideCut] at h
    cases e : augment es s t with
    | inl ys => rw [e] at h; contradiction
    | inr rs =>
      rw [e] at h out
      have push : Push es s t rs := out
      rw [push.drop hs ht]
      first | exact Nat.zero_lt_succ _ | rename_i n ih; exact Nat.succ_lt_succ (ih h)

end URMSeparator.Flow

#print axioms URMSeparator.Flow.Push.extend
#print axioms URMSeparator.Flow.augment_spec
#print axioms URMSeparator.Flow.decideCut
#print axioms URMSeparator.Flow.minimum
#print axioms URMSeparator.Flow.found
#print axioms URMSeparator.Flow.failed
