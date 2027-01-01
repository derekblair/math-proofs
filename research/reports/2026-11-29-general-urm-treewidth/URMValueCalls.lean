import URMStorage

namespace URMChoice
variable {K R : Type} [CommRing R]

/-- One times call per position mapped in extend. A join runs a
right bind inside the left bind. Neither counts a rejected branch. -/
def products (xs : Rows K R) (g : K → Rows K R) :=
  (xs.map fun x => (g x.1).length).sum

theorem products_eq (xs : Rows K R) (g : K → Rows K R) :
    products xs g = (bindRows xs g).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold products bindRows at ih ⊢
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,ih]
    simp only [extend,List.length_map]

variable [DecidableEq K]

def timesCalls : Plan K R → ℕ
  | .leaf _ => 0
  | .unary g t => products (table t) g
  | .join g l r =>
    products (table l) (fun k => bindRows (table r) (g k)) +
      ((table l).map fun x => products (table r) (g x.1)).sum

theorem times_bound (t : Plan K R) : timesCalls t ≤ 2*(incoming t).length := by
  cases t with
  | leaf xs => exact Nat.zero_le _
  | unary g t => rw [timesCalls,products_eq,incoming]; omega
  | join g l r =>
    have eq : ((table l).map fun x => products (table r) (g x.1)).sum =
        products (table l) (fun k => bindRows (table r) (g k)) := by
      change _ = ((table l).map fun x => (bindRows (table r) (g x.1)).length).sum
      simp only [products_eq]
    rw [timesCalls,eq,products_eq,incoming,two_mul]


def hitKey (k : K) : Rows K R → ℕ
  | [] => 0
  | (j,_) :: xs => if k = j then 1 else hitKey k xs

theorem hit_length (k : K) (x : Value R) (xs : Rows K R) :
    hitKey k xs + (put k x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨j,v⟩ := y
    by_cases h : k = j
    · simp only [hitKey,put,ite_eq_left h,List.length_cons]; omega
    · simp only [hitKey,put,ite_eq_right h,List.length_cons]; omega

def bestCalls : Rows K R → ℕ
  | [] => 0
  | (k,_) :: xs => bestCalls xs + hitKey k (collect xs)

theorem best_length (xs : Rows K R) :
    bestCalls xs + (collect xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨k,v⟩ := y
    have step := hit_length k v (collect ys)
    rw [bestCalls,collect,List.length_cons]
    omega

end URMChoice

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMChoice URMTreewidth
variable {b : ℕ} {R : Type} [CommRing R]

/-- Price one multiplication of values (weight sum and polynomial
product) at P, and one competition (maximum and sum on ties) at A.
Includes the entire collection, excluding the final root probe. -/
def valueCost (X : R) (P A : ℕ) (t : Tree b) :=
  timesCalls (compile X t) * P + bestCalls (incoming (compile X t)) * A

theorem value_bound (X : R) (P A : ℕ) (t : Tree b) :
    valueCost X P A t ≤ attempts b * (2*P+A) := by
  have size := incoming_length X t
  have mul := (times_bound (compile X t)).trans (Nat.mul_le_mul_left 2 size)
  have add : bestCalls (incoming (compile X t)) ≤ attempts b :=
    (Nat.le_add_right _ _).trans
      ((best_length (incoming (compile X t))).le.trans size)
  rw [valueCost,mul_add,← mul_assoc,mul_comm (attempts b) 2]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ mul) (Nat.mul_le_mul_right _ add)

theorem scheduled_values {V : Type} [DecidableEq V] (X : R) (a : Input V)
    (t : ℕ) (td : NiceTD V) (P A : ℕ) :
    total (valueCost X P A) (instructions a t td) ≤
      td.nodeCount * (attempts (t+1) * (2*P+A)) := by
  simpa only [instructions,schedule_nodes] using
    total_bound _ _ (value_bound X P A) (instructions a t td)

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMChoice.products_eq
#print axioms URMChoice.times_bound
#print axioms URMChoice.hit_length
#print axioms URMChoice.best_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.value_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.scheduled_values
