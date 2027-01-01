import URMPostorderVertexCut

/-!
Count frontier tests in the executable list version of the cut search.
One test checks whether the two endpoints of a unit arc straddle the
visited set in the forward direction. This is not a unit bit charge.
-/
namespace URMSeparator.Flow

variable {α : Type}

private def probe (p : α → Bool) : List α → Nat × Option α
  | [] => (0,none)
  | x :: xs => if p x then (1,some x) else
      let a := probe p xs
      (a.1+1,a.2)

private theorem probe_spec (p : α → Bool) (xs : List α) :
    (probe p xs).2 = xs.find? p ∧ (probe p xs).1 ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons x xs ih =>
    cases e : p x <;> simp [probe,List.find?,e,ih]

variable [DecidableEq α]

private def sweep (t : α) : Nat → List (α × α) → List α → (α → List (α × α)) →
    Nat × (List α ⊕ List (α × α))
  | 0, _, xs, table => (0,if t ∈ xs then .inr (table t) else .inl xs)
  | n+1, todo, xs, table =>
    if t ∈ xs then (0,.inr (table t)) else
    let hit := probe (fun e : α × α => decide (e.1 ∈ xs ∧ e.2 ∉ xs)) todo
    match hit.2 with
    | none => (hit.1,.inl xs)
    | some e =>
      let a := sweep t n (todo.erase e) (e.2 :: xs)
        (fun y => if y = e.2 then flip (table e.1) e else table y)
      (hit.1+a.1,a.2)

private theorem sweep_spec (t : α) (n : Nat) (todo : List (α × α)) (xs : List α)
    (table : α → List (α × α)) :
    let a := sweep t n todo xs table
    a.2 = explore t n todo xs table ∧ a.1 ≤ n*todo.length := by
  induction n generalizing todo xs table with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨eq,le⟩ := probe_spec (fun e : α × α => decide (e.1 ∈ xs ∧ e.2 ∉ xs)) todo
    rw [sweep,explore,Nat.succ_mul]
    dsimp only
    split
    · exact ⟨rfl,Nat.zero_le _⟩
    rw [eq]
    cases found : todo.find? (fun e => decide (e.1 ∈ xs ∧ e.2 ∉ xs))
    · exact ⟨rfl,Nat.le_trans le (Nat.le_add_left _ _)⟩
    · rename_i e
      obtain ⟨same,cost⟩ := ih (todo.erase e) (e.2 :: xs)
        (fun y => if y = e.2 then flip (table e.1) e else table y)
      exact ⟨same,by
        rw [Nat.add_comm (n*todo.length)]
        exact Nat.add_le_add le (Nat.le_trans cost
          (Nat.mul_le_mul_left _ List.length_erase_le))⟩

/-- Return (residual searches, frontier tests, cut decision). -/
def measured (es : List (α × α)) (s t : α) (r : Nat) : Nat × Nat × Option (List α) :=
  let a := sweep t es.length es [s] (fun _ => es)
  match a.2 with
  | .inl xs => (1,a.1,some xs)
  | .inr rs =>
    match r with
    | 0 => (1,a.1,none)
    | n+1 =>
      let b := measured rs s t n
      (b.1+1,a.1+b.2.1,b.2.2)

theorem measured_spec (es : List (α × α)) (s t : α) (r : Nat) :
    let a := measured es s t r
    a.2.2 = decideCut es s t r ∧ a.1 ≤ r+1 ∧
      a.2.1 ≤ (r+1)*(es.length*es.length) := by
  induction r generalizing es with
  | _ =>
    obtain ⟨eq,le⟩ := sweep_spec t es.length es [s] (fun _ => es)
    change _ = augment es s t at eq
    rw [measured,decideCut]
    dsimp only
    rw [eq]
    have out := augment_spec es s t
    cases e : augment es s t with
    | inl xs => exact ⟨rfl,by simp,Nat.le_trans le (Nat.le_mul_of_pos_left _ (by omega))⟩
    | inr rs =>
      rw [e] at out
      first
      | exact ⟨rfl,Nat.le_refl _,by rw [Nat.one_mul]; exact le⟩
      | rename_i n ih
        obtain ⟨same,num,cost⟩ := ih rs
        have h : Push es s t rs := out
        rw [h.size] at cost
        refine ⟨same,Nat.succ_le_succ num,?_⟩
        rw [Nat.succ_mul,Nat.add_comm]
        exact Nat.add_le_add le cost

end URMSeparator.Flow

namespace URMSeparator.VertexCut

private theorem flat_bound {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (each : ∀ x, (f x).length ≤ n) : (xs.flatMap f).length ≤ n*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add ih (each x)

def limit (n r : Nat) := n + (r+1)*(3*n+n*n)

theorem network_bound (adj : Nat → Nat → Bool) (U A C : List Nat) (r : Nat)
    (a : A.length ≤ U.length) (c : C.length ≤ U.length) :
    (network adj U A C r).length ≤ limit U.length r := by
  unfold network limit
  rw [List.length_append,List.length_map]
  refine Nat.add_le_add (List.length_filter_le _ _) ?_
  refine Nat.le_trans (flat_bound _ _ (r+1) (by simp)) (Nat.mul_le_mul_left _ ?_)
  unfold protectedArcs
  simp only [List.length_append,List.length_map]
  have l : (links adj U).length ≤ U.length*U.length :=
    flat_bound _ _ U.length (fun x => by rw [List.length_map]; exact List.length_filter_le _ _)
  have t := List.length_filter_le (fun x => decide (x ∈ A ∨ x ∈ C)) U
  omega

/-- Per fixed terminal assignment. The first two coordinates count
searches and arc tests. The last reproduces the returned certificate. -/
def measured (adj : Nat → Nat → Bool) (U A C : List Nat) (r : Nat) :=
  let a := Flow.measured (network adj U A C r) Node.source Node.sink r
  (a.1,a.2.1,a.2.2.map fun xs =>
    let q := fun v => decide (v ∈ xs)
    (deleted U A C q, fun v => q (Node.input v)))

theorem measured_spec (adj : Nat → Nat → Bool) (U A C : List Nat) (r : Nat)
    (a : A.length ≤ U.length) (c : C.length ≤ U.length) :
    let t := measured adj U A C r
    let m := limit U.length r
    t.2.2 = search adj U A C r ∧ t.1 ≤ r+1 ∧ t.2.1 ≤ (r+1)*(m*m) := by
  obtain ⟨eq,n,cost⟩ := Flow.measured_spec (network adj U A C r) Node.source Node.sink r
  have size := network_bound adj U A C r a c
  exact ⟨by simp only [measured,eq,search],n,
    Nat.le_trans cost (Nat.mul_le_mul_left _ (Nat.mul_le_mul size size))⟩

end URMSeparator.VertexCut

#print axioms URMSeparator.Flow.measured_spec
#print axioms URMSeparator.VertexCut.network_bound
#print axioms URMSeparator.VertexCut.measured_spec
