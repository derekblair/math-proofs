import URMCollectionCost

namespace URMChoice
variable {R K : Type} [CommRing R] {X : R} {n m : ℕ} {p q : R}

/-- A budget counts signed monomials before any cancellation. It follows
the actual ring operations, without choosing a polynomial representation. -/
inductive Terms (X : R) : ℕ → R → Prop
  | zero (n : ℕ) : Terms X n 0
  | atom (i d : ℕ) : Terms X 1 ((-1 : R)^i * (-X)^d)
  | add {n m : ℕ} {p q : R} : Terms X n p → Terms X m q → Terms X (n+m) (p+q)
  | grow {n m : ℕ} {p : R} : Terms X n p → n ≤ m → Terms X m p

theorem Terms.shift (h : Terms X n p) (i d : ℕ) :
    Terms X n (((-1 : R)^i * (-X)^d) * p) := by
  induction h with
  | zero n => rw [mul_zero]; exact .zero _
  | atom j e =>
    have eq : ((-1 : R)^i * (-X)^d) * ((-1 : R)^j * (-X)^e) =
        (-1 : R)^(i+j) * (-X)^(d+e) := by rw [pow_add,pow_add]; ring
    rw [eq]
    exact .atom _ _
  | add _ _ left right => rw [mul_add]; exact left.add right
  | grow _ le ih => exact ih.grow le

theorem Terms.mul (hp : Terms X n p) (hq : Terms X m q) : Terms X (n*m) (p*q) := by
  induction hp with
  | zero n => rw [zero_mul]; exact .zero _
  | atom i d => rw [one_mul]; exact hq.shift i d
  | add _ _ left right => rw [add_mul,add_mul]; exact left.add right
  | grow _ le ih => exact ih.grow (Nat.mul_le_mul_right _ le)

def Cheap (X : R) (n : ℕ) (xs : Rows K R) := ∀ y ∈ xs, Terms X n y.2.2

theorem Cheap.bind {xs : Rows K R} {g : K → Rows K R} (h : Cheap X n xs)
    (step : ∀ k, Cheap X m (g k)) : Cheap X (n*m) (bindRows xs g) := by
  intro y hy
  obtain ⟨u,hu,v,hv,rfl⟩ := split_bind hy
  exact (h u hu).mul (step _ v hv)

theorem Cheap.probe_sum [DecidableEq K] {xs : Rows K R} (h : Cheap X n xs) (k : K) (w : ℤ) :
    Terms X (xs.length*n) (xs.map fun x => if x.1 = k then atWeight x.2 w else 0).sum := by
  induction xs with
  | nil => rw [List.map_nil,List.sum_nil]; exact .zero _
  | cons y ys ih =>
    rw [List.length_cons,add_mul,one_mul,Nat.add_comm,List.map_cons,List.sum_cons]
    refine Terms.add ?_ (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    by_cases a : y.1 = k
    · rw [if_pos a,atWeight]
      split
      · exact h y (by simp)
      · exact .zero _
    · rw [if_neg a]; exact .zero _

/-- The probed value of a collected list has the same budget even
when the winning score is attained many times. -/
theorem Cheap.stored [DecidableEq K] {xs ys : Rows K R} (h : Cheap X n xs)
    (distinct : (ys.map Prod.fst).Nodup)
    (same : ∀ k, eval (probe k) ys = eval (probe k) xs) :
    Cheap X (xs.length*n) ys := by
  rintro ⟨k,v⟩ mem
  have eq := (same k).symm.trans (probe_stored k v ys distinct mem)
  have stop : ¬ Reaches (v.1+1) (eval (probe k) xs) := by simp [eq,Reaches]
  have mass : v.2 = (xs.map fun x => if x.1 = k then atWeight x.2 v.1 else 0).sum := by
    simpa [eq,coefficient,atWeight] using coefficient_eval k v.1 xs stop
  change Terms X _ v.2
  rw [mass]
  exact h.probe_sum k v.1

theorem Cheap.partial_collect [DecidableEq K] {xs : Rows K R} (h : Cheap X n xs)
    (i : ℕ) : Cheap X (xs.length*n) (collect (xs.drop i)) := by
  have small : Cheap X n (xs.drop i) := by
    intro x hx
    apply h
    simpa only [List.take_append_drop] using List.mem_append_right (xs.take i) hx
  have cost := small.stored (distinct_collect (xs.drop i)) (fun k => eval_collect (probe k) _)
  intro y hy
  exact (cost y hy).grow (Nat.mul_le_mul_right _ (by simp))

end URMChoice

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMChoice

theorem term_coefficient {n : ℕ} {p : Poly} (h : Terms Polynomial.X n p) (k : ℕ) :
    (p.coeff k).natAbs ≤ n := by
  induction h with
  | zero => simp
  | atom i d => exact (mono_envelope (2*d) k d i le_rfl).1
  | add _ _ left right =>
    rw [Polynomial.coeff_add]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add left right)
  | grow _ le ih => exact ih.trans le

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMChoice.Terms.shift
#print axioms URMChoice.Terms.mul
#print axioms URMChoice.Cheap.bind
#print axioms URMChoice.Cheap.probe_sum
#print axioms URMChoice.Cheap.stored
#print axioms URMChoice.Cheap.partial_collect
#print axioms URMForestLift.Reduction.Summary.Bits.Program.term_coefficient
