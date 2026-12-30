import MathProofs.HasseJump.AnchorCost

/-! # The size identity for the padded query

The padding compensates for the size of all items with finite upper
endpoints. The sink items remain. Add the shift back on the left so
the final identity needs no truncated subtraction.
-/

namespace HasseJump.AnchorOrder

def mass (es : List Item) := (es.map fun e => e.2.2).sum

def sinkMass (k : ℕ) (es : List Item) :=
  (es.map fun e => bif decide (e.2.1 < k) then 0 else e.2.2).sum

theorem beta_le_mass (es : List Item) (i : ℕ) : beta es i ≤ mass es := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    unfold beta mass at ih ⊢
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    refine Nat.add_le_add ?_ ih
    cases decide (e.2.1 ≤ i) <;> simp

theorem mass_split (k : ℕ) (pos : 0 < k) (es : List Item) :
    mass es = beta es (k-1) + sinkMass k es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [mass,beta,sinkMass,List.map_cons,List.sum_cons] at ih ⊢
    by_cases h : e.2.1 < k
    · rw [decide_eq_true h,decide_eq_true (show e.2.1 ≤ k-1 by omega),
        Bool.cond_true,Bool.cond_true]
      omega
    · rw [decide_eq_false h,decide_eq_false (show ¬ e.2.1 ≤ k-1 by omega),
        Bool.cond_false,Bool.cond_false]
      omega

private theorem private_mass (es : List Item) (pos : ∀ e ∈ es, 0 < e.2.2) :
    es.length + ((List.range es.length).map fun i =>
      (es.getD i (0,0,0)).2.2 - 1).sum = mass es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h := pos e List.mem_cons_self
    specialize ih (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,
      List.getD_cons_zero,List.sum_cons]
    simp only [Function.comp_def,List.getD_cons_succ,mass,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem sum_next (f : ℕ → ℕ) (n : ℕ) :
    ((List.range (n+1)).map f).sum = ((List.range n).map f).sum + f n := by
  rw [List.range_succ,List.map_append,List.sum_append]
  simp

private theorem split_sum (f : ℕ → ℕ) (k m : ℕ) :
    ((List.range (k+m)).map f).sum =
      ((List.range k).map f).sum + ((List.range m).map fun i => f (k+i)).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ,sum_next,sum_next (fun i => f (k+i)) m,ih,Nat.add_assoc]

theorem raw_size (w : Request) (pos : ∀ e ∈ w.2.2.2, 0 < e.2.2) :
    size (expand w) = w.1 + ((List.range w.1).map (padding w)).sum + mass w.2.2.2 := by
  have first : (List.range w.1).map (amount w) = (List.range w.1).map (padding w) := by
    apply List.map_congr_left
    intro i hi
    rw [amount,decide_eq_true (List.mem_range.mp hi),Bool.cond_true]
  have rest (i : ℕ) : amount w (w.1+i) = (w.2.2.2.getD i (0,0,0)).2.2 - 1 := by
    rw [amount,decide_eq_false (show ¬ w.1+i < w.1 by omega),Bool.cond_false,
      Nat.add_sub_cancel_left]
  rw [size,cutoff_expand]
  simp only [expand,List.length_flatMap,copies,List.length_map,List.length_range]
  rw [split_sum,first]
  simp only [rest]
  have := private_mass w.2.2.2 pos
  omega

theorem prefix_size (w : Request) (big : w.2.2.1 + 1 + mass w.2.2.2 ≤ w.2.1) (n : ℕ) :
    (n+1) + ((List.range (n+1)).map (padding w)).sum + w.2.2.1 + beta w.2.2.2 n =
      (n+1)*w.2.1 := by
  induction n with
  | zero =>
    have := beta_le_mass w.2.2.2 0
    rw [sum_next,padding,decide_eq_true rfl,Bool.cond_true]
    simp only [Nat.zero_add,one_mul,List.range_zero,List.map_nil,List.sum_nil]
    omega
  | succ n ih =>
    have := beta_le_mass w.2.2.2 (n+1)
    have mono := beta_mono w.2.2.2 (show n ≤ n+1 from Nat.le_succ n)
    rw [sum_next,padding,decide_eq_false (Nat.succ_ne_zero n),Bool.cond_false,
      Nat.add_sub_cancel,Nat.add_mul,one_mul,Nat.sub_sub]
    omega

theorem exact_size (w : Request) (k : 0 < w.1) (pos : ∀ e ∈ w.2.2.2, 0 < e.2.2)
    (big : w.2.2.1 + 1 + mass w.2.2.2 ≤ w.2.1) :
    size (expand w) + w.2.2.1 = w.1*w.2.1 + sinkMass w.1 w.2.2.2 := by
  have total := prefix_size w big (w.1-1)
  rw [Nat.sub_add_cancel k] at total
  rw [raw_size w pos,mass_split w.1 k]
  omega

theorem build_size (w : Request) (k : 0 < w.1) (pos : ∀ e ∈ w.2.2.2, 0 < e.2.2)
    (big : w.2.2.1 + 1 + mass w.2.2.2 ≤ w.2.1) :
    (build w).val.1.code.N + 2*w.2.2.1 = 2*(w.1*w.2.1 + sinkMass w.1 w.2.2.2) := by
  change 2 * size (expand w) + _ = _
  rw [← Nat.mul_add,exact_size w k pos big]

end HasseJump.AnchorOrder
