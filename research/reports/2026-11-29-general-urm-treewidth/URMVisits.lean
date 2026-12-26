import URMSize

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMChoice
variable {b n k m j : ℕ} {R : Type} [CommRing R]

def states (b : ℕ) := (4*b+2)^(15*b+2)
def branches (b : ℕ) := (7*b+2)^(7*b+1) + 1

/-- Charge even the candidates that fail a compatibility check. -/
def introVisits (s : Row b n m) :=
  Fintype.card (Code (Introduce.Domain s)) + 1

def joinVisits (s : Row b n m) (_t : Row b k j) :=
  Fintype.card (Code (Pins s.1 (Fin m ⊕ Fin j)))

theorem introVisits_le (s : Row b n m) (hm : m ≤ 3*b) : introVisits s ≤ branches b := by
  unfold introVisits branches
  apply Nat.add_le_add_right
  rw [← Finset.card_univ]
  apply codes_bound
  rw [Introduce.Domain,Pins,Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
  have := pins_bound s.1
  omega

theorem joinVisits_le (s : Row b n m) (t : Row b k j)
    (hm : m ≤ 3*b) (hj : j ≤ 3*b) : joinVisits s t ≤ branches b := by
  unfold joinVisits branches
  apply le_trans _ (Nat.le_succ _)
  rw [← Finset.card_univ]
  apply codes_bound
  rw [Pins,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have := pins_bound s.1
  omega

def charge (xs : Rows (State b) R) (cost : State b → ℕ) :=
  (xs.map fun p => cost p.1).sum

theorem charge_le (xs : Rows (State b) R) (cost : State b → ℕ) (c : ℕ)
    (hs : Sound xs) (hc : ∀ u, Good u → cost u ≤ c) : charge xs cost ≤ xs.length*c := by
  induction xs with
  | nil => simp [charge]
  | cons p ps ih =>
    have head := hc p.1 (hs p (by simp))
    have tail := ih (fun q h => hs q (List.mem_cons_of_mem _ h))
    simp only [charge,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    unfold charge at tail
    omega

def localVisits (X : R) : Tree b → ℕ
  | .empty => 1
  | .add _ t => charge (table (compile X t)) fun u => introVisits u.2.2
  | .drop _ t => (table (compile X t)).length
  | .edge _ _ _ _ _ t => 2 * (table (compile X t)).length
  | .join l r => charge (table (compile X l)) fun u =>
      charge (table (compile X r)) fun v => joinVisits u.2.2 v.2.2

theorem localVisits_le (X : R) (t : Tree b) :
    localVisits X t ≤ states b * (states b * branches b) := by
  have pos : 1 ≤ states b := by
    change 0 < (4*b+2)^(15*b+2)
    positivity
  have two : 2 ≤ branches b := by
    have : 0 < (7*b+2)^(7*b+1) := by positivity
    unfold branches
    omega
  have step : branches b ≤ states b * branches b :=
    le_mul_of_one_le_left (Nat.zero_le _) pos
  have cap : 2 * states b ≤ states b * (states b * branches b) := by
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ (two.trans step)
  cases t with
  | empty =>
    rw [localVisits]
    omega
  | add x t =>
    rw [localVisits]
    refine (charge_le _ _ (branches b) (table_good X t) ?_).trans
      (Nat.mul_le_mul (table_length X t) step)
    exact fun u hu => introVisits_le u.2.2 hu.2.2.1
  | drop x t =>
    rw [localVisits]
    have h : (table (compile X t)).length ≤ states b := table_length X t
    omega
  | edge x y req allow w t =>
    rw [localVisits]
    exact (Nat.mul_le_mul_left _ (table_length X t)).trans cap
  | join l r =>
    rw [localVisits]
    refine (charge_le _ _ (states b * branches b) (table_good X l) ?_).trans
      (Nat.mul_le_mul_right _ (table_length X l))
    intro u hu
    refine (charge_le _ _ (branches b) (table_good X r) ?_).trans
      (Nat.mul_le_mul_right _ (table_length X r))
    exact fun v hv => joinVisits_le u.2.2 v.2.2 hu.2.2.1 hv.2.2.1

def total (cost : Tree b → ℕ) : Tree b → ℕ
  | .empty => cost .empty
  | .add x t => total cost t + cost (.add x t)
  | .drop x t => total cost t + cost (.drop x t)
  | .edge x y r a w t => total cost t + cost (.edge x y r a w t)
  | .join l r => total cost l + total cost r + cost (.join l r)

theorem total_bound (cost : Tree b → ℕ) (limit : ℕ) (h : ∀ t, cost t ≤ limit)
    (t : Tree b) : total cost t ≤ total (fun _ => 1) t * limit := by
  induction t with
  | empty => simpa [total] using h .empty
  | add x t ih =>
    simp only [total,add_mul,one_mul]
    exact Nat.add_le_add ih (h _)
  | drop x t ih =>
    simp only [total,add_mul,one_mul]
    exact Nat.add_le_add ih (h _)
  | edge x y req allow w t ih =>
    simp only [total,add_mul,one_mul]
    exact Nat.add_le_add ih (h _)
  | join l r hl hr =>
    simp only [total,add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add hl hr) (h _)

/-- Candidate visits with one table per node. This counter does not
charge for generating, sorting, scanning or canonicalizing a candidate. -/
theorem visits_bound (X : R) (t : Tree b) :
    total (localVisits X) t ≤ total (fun _ => 1) t * (states b * (states b * branches b)) :=
  total_bound _ _ (localVisits_le X) t

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.introVisits_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.joinVisits_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.charge_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.localVisits_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.total_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.visits_bound
