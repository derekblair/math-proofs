import MathProofs.Erdos151.RamseyBudgetRows

/-! Weight an independent test set by the price of one miss. Each row
must pay a minimum amount in length and misses. The surviving tuples
bound both payments, even when a row occurs more than once. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Weight97

/-- Entries give a mask, its cardinality, and a nonnegative weight. -/
abbrev Prices := List (ℕ × ℕ × ℕ)

def price (x : ℕ) : Prices → ℕ
  | [] => 0
  | (a,_,w) :: ps => (if a &&& x == 0 then w else 0) + price x ps

def allowance (k : ℕ) : Prices → ℕ
  | [] => 0
  | (_,s,w) :: ps => (k+1-s)*w + allowance k ps

def validPrices (g : List ℕ) (ps : Prices) : Bool :=
  ps.all fun z => decide ((z.1,z.2.1) ∈ largest g z.2.1)

def lower (g : List ℕ) (ps : Prices) (c b : ℕ) : Bool :=
  (allRows g).all fun z => decide (b ≤ c*z.2 + price z.1 ps)

variable {g xs : List ℕ} {ps : Prices} {d k c t b : ℕ}

private theorem collect (a s w : ℕ) :
    (xs.map fun x => price x ((a,s,w)::ps)).sum =
    (xs.filter fun x => a &&& x == 0).length*w + (xs.map fun x => price x ps).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,price,List.filter_cons]
    split
    · rw [List.length_cons,Nat.succ_mul]
      omega
    omega

private theorem upper (ok : validPrices g ps = true) (pass : respects g k xs = true) :
    (xs.map fun x => price x ps).sum ≤ allowance k ps := by
  induction ps with
  | nil =>
    simp [price,allowance]
  | cons z ps ih =>
    obtain ⟨a,s,w⟩ := z
    rw [collect,allowance]
    unfold validPrices at ok
    rw [List.all_cons,Bool.and_eq_true] at ok
    have i : (a,s) ∈ largest g s := of_decide_eq_true ok.1
    have count : s + (xs.filter fun x => a &&& x == 0).length ≤ k+1 :=
      of_decide_eq_true (List.all_eq_true.mp pass _ (List.mem_filter.mp i).1)
    exact Nat.add_le_add (Nat.mul_le_mul_right w (by omega)) (ih ok.2)

private theorem pay {pool : List Pick} (m : xs ∈ within d t pool)
    (each : ∀ x ∈ pool, b ≤ c*x.size + price x.bits ps) :
    d*b ≤ c*t + (xs.map fun x => price x ps).sum := by
  induction d generalizing t pool xs with
  | zero => simp
  | succ d ih =>
    rw [within,List.mem_flatMap] at m
    obtain ⟨x,i,u⟩ := m
    split at u
    next ht =>
      obtain ⟨ys,j,rfl⟩ := List.mem_map.mp u
      have tail := ih j (fun y l => each y (List.mem_filter.mp l).1)
      have one := each x i
      have le : x.size ≤ t := by rw [Nat.succ_mul] at ht; omega
      have eq := congrArg (c * ·) (Nat.add_sub_of_le le)
      rw [Nat.mul_add] at eq
      rw [Nat.succ_mul,List.map_cons,List.sum_cons]
      omega
    exact (List.not_mem_nil u).elim

theorem empty (ok : validPrices g ps = true) (cost : lower g ps c b = true)
    (gap : c*t + allowance k ps < d*b) : survivors g k d t false = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro xs m
  obtain ⟨inside,pass⟩ := List.mem_filter.mp m
  have lo := pay (b := b) (c := c) (ps := ps) inside (by
    intro x i
    obtain ⟨z,j,rfl⟩ := List.mem_map.mp i
    exact of_decide_eq_true (List.all_eq_true.mp cost z j))
  exact (not_le_of_gt gap) (lo.trans (Nat.add_le_add_left (upper ok pass) _))

end Erdos151.ActiveCuts.RowMasks.CutSearch.Weight97
