import Lean

namespace ExactPairConvolution
universe u v w

abbrev Point := Nat × Nat
abbrev Histogram (α : Type u) := List (α × Nat)

def plus (a b : Point) : Point := (a.1+b.1, a.2+b.2)

def dot {α : Type u} : Histogram α → (α → Nat) → Nat
  | [], _ => 0
  | (a,n)::rows, weight => n * weight a + dot rows weight

/-- A sparse histogram updater, allocating a bin only on first occurrence. -/
def bump {α : Type u} [DecidableEq α] (a : α) : Histogram α → Histogram α
  | [] => [(a,1)]
  | (b,n)::rows => if a=b then (b,n+1)::rows else (b,n)::bump a rows

def histogram {α : Type u} [DecidableEq α] : List α → Histogram α
  | [] => []
  | a::as => bump a (histogram as)

def weighted {α : Type u} (f : α → Nat) : List α → Nat
  | [] => 0
  | a::as => f a + weighted f as

def indicator (b : Bool) : Nat := if b then 1 else 0

def count {α : Type u} (p : α → Bool) (xs : List α) : Nat :=
  weighted (indicator ∘ p) xs

theorem dot_bump {α : Type u} [DecidableEq α] (h : Histogram α)
    (a : α) (weight : α → Nat) :
    dot (bump a h) weight = weight a + dot h weight := by
  induction h with
  | nil => simp [bump,dot]
  | cons b hs ih =>
    rcases b with ⟨b,n⟩
    by_cases he : a=b
    · subst b
      simp [bump,dot,Nat.right_distrib,Nat.add_comm,Nat.add_left_comm]
    · simp [bump,dot,he,ih,Nat.add_assoc,Nat.add_left_comm]

theorem dot_histogram {α : Type u} [DecidableEq α] (xs : List α) (weight : α → Nat) :
    dot (histogram xs) weight = weighted weight xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [histogram,weighted,dot_bump,ih]

theorem weighted_append {α : Type u} (f : α → Nat) (xs ys : List α) :
    weighted f (xs++ys) = weighted f xs + weighted f ys := by
  induction xs with
  | nil => simp [weighted]
  | cons a as ih => simp [weighted,ih,Nat.add_assoc]

theorem weighted_map {α : Type u} {β : Type v} (w : β → Nat) (f : α → β) (xs : List α) :
    weighted w (xs.map f) = weighted (w ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [weighted,ih]

theorem weighted_flatMap {α : Type u} {β : Type v} (w : β → Nat) (f : α → List β)
    (xs : List α) :
    weighted w (xs.flatMap f) = weighted (fun a => weighted w (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [weighted,List.flatMap_cons,weighted_append,ih]

theorem weighted_congr {α : Type u} (f g : α → Nat) (xs : List α)
    (h : ∀ a ∈ xs, f a = g a) : weighted f xs = weighted g xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [weighted]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem hist_contains_key {α : Type u} [DecidableEq α] (xs : List α) (q : α) :
    dot (histogram xs) (fun k => if k=q then 1 else 0) =
      count (fun k => decide (k=q)) xs := by
  rw [dot_histogram]
  unfold count
  apply weighted_congr
  intro k hk
  simp [indicator]

def eventCount (event : Point → Bool) (p : Histogram Point) :
    Histogram Point → Nat :=
  fun q => dot p (fun a => dot q fun b => indicator (event (plus a b)))

/-- Equivalent executable presentation: for each two local bins, add
their multiplicity product exactly when their coordinatewise sum is in
the requested event. -/
def rowProducts (event : Point → Bool) (a : Point) (n : Nat) :
    Histogram Point → Nat
  | [] => 0
  | (b,m)::bs =>
    (if event (plus a b) then n*m else 0) + rowProducts event a n bs

def sumProducts (event : Point → Bool) :
    Histogram Point → Histogram Point → Nat
  | [], _ => 0
  | (a,n)::as, bs => rowProducts event a n bs + sumProducts event as bs

theorem rowProducts_dot (event : Point → Bool) (a : Point) (n : Nat) (bs : Histogram Point) :
    rowProducts event a n bs = n * dot bs (fun b => indicator (event (plus a b))) := by
  induction bs with
  | nil => simp [rowProducts,dot]
  | cons b bs ih =>
    rcases b with ⟨b,m⟩
    cases he : event (plus a b) <;>
      simp [rowProducts,dot,indicator,he,ih,Nat.mul_add,Nat.mul_assoc]

theorem sumProducts_dot (event : Point → Bool) (as bs : Histogram Point) :
    sumProducts event as bs = eventCount event as bs := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rcases a with ⟨a,n⟩
    simp only [sumProducts,rowProducts_dot,ih,eventCount,dot]

def cartesian {α : Type u} {β : Type v} (as : List α) (bs : List β) : List (α × β) :=
  as.flatMap fun a => bs.map fun b => (a,b)

/-- Exact event counting against an actual Cartesian witness roster,
including all multiplicities in the two original components. -/
theorem count_cartesian_event {α : Type u} {β : Type v}
    (as : List α) (bs : List β) (left : α → Point) (right : β → Point)
    (event : Point → Bool) :
    count (fun ab => event (plus (left ab.1) (right ab.2))) (cartesian as bs) =
      sumProducts event (histogram (as.map left)) (histogram (bs.map right)) := by
  rw [sumProducts_dot]
  unfold eventCount count cartesian
  rw [weighted_flatMap,dot_histogram,weighted_map]
  apply weighted_congr
  intro a ha
  simp only [Function.comp_apply]
  rw [dot_histogram,weighted_map,weighted_map]
  rfl

/-- A single two-dimensional coefficient is the singleton-event case. -/
theorem count_cartesian_coefficient {α : Type u} {β : Type v}
    (as : List α) (bs : List β) (left : α → Point) (right : β → Point) (k : Point) :
    count (fun ab => decide (plus (left ab.1) (right ab.2) = k)) (cartesian as bs) =
      sumProducts (fun z => decide (z=k)) (histogram (as.map left)) (histogram (bs.map right)) :=
  count_cartesian_event as bs left right (fun z => decide (z=k))

#print axioms hist_contains_key
#print axioms count_cartesian_event
#print axioms count_cartesian_coefficient
end ExactPairConvolution
