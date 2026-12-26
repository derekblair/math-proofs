import URMPartialBuckets

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMChoice

namespace Storage
variable {K : Type} {D E W U : ℕ} {x y : Value Poly}

def Fits (D W : ℕ) (v : Value Poly) := v.1.natAbs ≤ W ∧ v.2.natDegree ≤ D
def Bounded (D W : ℕ) (xs : Rows K Poly) := ∀ x ∈ xs, Fits D W x.2

theorem product (hx : Fits D W x) (hy : Fits E U y) :
    Fits (D+E) (W+U) (times x y) := by
  refine ⟨(Int.natAbs_add_le ..).trans (Nat.add_le_add hx.1 hy.1),?_⟩
  change (x.2 * y.2).natDegree ≤ _
  refine le_trans ?_ (Nat.add_le_add hx.2 hy.2)
  apply Polynomial.natDegree_mul_le

theorem select (hx : Fits D W x) (w : ℤ) : (atWeight x w).natDegree ≤ D := by
  unfold atWeight
  split
  · exact hx.2
  · simp

theorem compete (hx : Fits D W x) (hy : Fits D W y) : Fits D W (best x y) := by
  constructor
  · change (max x.1 y.1).natAbs ≤ W
    rcases le_total x.1 y.1 with h|h
    · rw [max_eq_right h]; exact hy.1
    · rw [max_eq_left h]; exact hx.1
  · let w := max x.1 y.1
    change (atWeight x w + atWeight y w).natDegree ≤ D
    refine le_trans ?_ (max_le (select hx w) (select hy w))
    apply Polynomial.natDegree_add_le

theorem bind {xs : Rows K Poly} {g : K → Rows K Poly}
    (h : Bounded D W xs) (step : ∀ k, Bounded E U (g k)) :
    Bounded (D+E) (W+U) (bindRows xs g) := by
  intro p hp
  obtain ⟨q,hq,z,hz,rfl⟩ := split_bind hp
  exact product (h q hq) (step _ z hz)

variable [DecidableEq K]

theorem put_bound (k : K) (hx : Fits D W x) {xs : Rows K Poly} (h : Bounded D W xs) :
    Bounded D W (put k x xs) := by
  induction xs with
  | nil =>
    intro p hp
    rw [put,List.mem_singleton] at hp
    subst p
    exact hx
  | cons p xs ih =>
    obtain ⟨j,v⟩ := p
    have head : Fits D W v := h (j,v) (by simp)
    have tail : Bounded D W xs := fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [put]
    split
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact compete hx head
      · exact tail p hp
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact head
      · exact ih tail p hp

theorem collect_bound {xs : Rows K Poly} (h : Bounded D W xs) :
    Bounded D W (collect xs) := by
  induction xs with
  | nil => exact h
  | cons p xs ih =>
    obtain ⟨k,v⟩ := p
    rw [collect]
    exact put_bound _ (h (k,v) (by simp)) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem suffix {xs : Rows K Poly} (h : Bounded D W xs) (i : ℕ) :
    Bounded D W (collect (xs.drop i)) := by
  apply collect_bound
  intro p hp
  apply h
  simpa only [List.take_append_drop] using List.mem_append_right (xs.take i) hp

end Storage
end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Storage.product
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Storage.select
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Storage.compete
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Storage.bind
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Storage.put_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Storage.collect_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Storage.suffix
