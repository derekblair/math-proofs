import HasseGridPairs

/-! The integer arithmetic behind the positive tails in check_grid_absolute.
Use signed coefficients and signed forward differences. Only the individual
values that will be counted must be nonnegative and fit their fields. -/
namespace HasseCounting.Stack.Minor.Packing
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

/-- Coefficients are numbered from the constant term. -/
def poly (d : ℕ) (p : ℕ → ℤ) (x : ℤ) :=
  ∑ k ∈ Finset.range (d+1), p k * x^k

def basis (w B j : ℕ) :=
  ∑ i ∈ Finset.range B, (2 : ℤ)^(w*i) * (i : ℤ)^j

def expanded (d : ℕ) (p : ℕ → ℤ) (w B : ℕ) (x : ℤ) :=
  ∑ k ∈ Finset.range (d+1), ∑ j ∈ Finset.range (k+1),
    basis w B j * (p k * x^(k-j) * (k.choose j : ℤ))

theorem expanded_eq (d : ℕ) (p : ℕ → ℤ) (w B : ℕ) (x : ℤ) :
    expanded d p w B x = ∑ i ∈ Finset.range B, (2 : ℤ)^(w*i) * poly d p (x+i) := by
  unfold expanded basis poly
  simp only [Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm x (i : ℤ),add_pow,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem pack_snoc (w : ℕ) (xs : List ℕ) (y : ℕ) :
    pack w (xs ++ [y]) = pack w xs + 2^(w*xs.length)*y := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [List.cons_append,pack,ih,pack,List.length_cons,Nat.mul_succ,pow_add]
    ring

private theorem pack_sum (w B : ℕ) (f : ℕ → ℕ) :
    (pack w ((List.range B).map f) : ℤ) =
      ∑ i ∈ Finset.range B, (2 : ℤ)^(w*i) * (f i : ℤ) := by
  induction B with
  | zero => simp [pack]
  | succ B ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,pack_snoc,List.length_map,
      List.length_range,Finset.sum_range_succ,Nat.cast_add,ih]
    push_cast <;> rfl

theorem expanded_ones (d : ℕ) (p : ℕ → ℤ) (w B : ℕ) (x : ℤ)
    (fit : ∀ i < B, 0 ≤ poly d p (x+i) ∧ poly d p (x+i) < 2^w) :
    ones (expanded d p w B x).toNat =
      ∑ i ∈ Finset.range B, ones (poly d p (x+i)).toNat := by
  let f := fun i : ℕ => (poly d p (x+i)).toNat
  have eq : expanded d p w B x = (pack w ((List.range B).map f) : ℤ) := by
    rw [expanded_eq,pack_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show (f i : ℤ) = poly d p (x+i) from Int.toNat_of_nonneg (fit i (Finset.mem_range.mp hi)).1]
  have fields : ∀ y ∈ (List.range B).map f, y < 2^w := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    obtain ⟨lo,up⟩ := fit i (List.mem_range.mp hi)
    have h : (f i : ℤ) < (2 : ℤ)^w := (Int.toNat_of_nonneg lo).trans_lt up
    exact_mod_cast h
  rw [eq,Int.toNat_natCast,ones_pack w _ fields,List.map_map,sum_range_list] <;> rfl

/-- The first column of the table of successive differences. -/
def difference : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f => f
  | j+1, f => difference j (fun a => f (a+1) - f a)

private theorem change_one (j : ℕ) (f : ℕ → ℤ) (a : ℕ) :
    difference (j+1) f a = difference j f (a+1) - difference j f a := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => exact ih (fun b => f (b+1) - f b)

private theorem linear (j n : ℕ) (c : ℕ → ℤ) (f : ℕ → ℕ → ℤ) (a : ℕ) :
    difference j (fun b => ∑ i ∈ Finset.range n, c i * f i b) a =
      ∑ i ∈ Finset.range n, c i * difference j (f i) a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    rw [change_one,ih,ih,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [change_one,mul_sub]

private theorem vanish (x s : ℤ) (j k : ℕ) (small : k < j) (a : ℕ) :
    difference j (fun b => (x + s*(b : ℤ))^k) a = 0 := by
  induction j generalizing k with
  | zero => omega
  | succ j ih =>
    have shift : (fun b : ℕ => (x + s*((b+1 : ℕ) : ℤ))^k - (x+s*(b : ℤ))^k) =
        fun b => ∑ i ∈ Finset.range k,
          (s^(k-i) * (k.choose i : ℤ)) * (x+s*(b : ℤ))^i := by
      funext b
      rw [show x + s*((b+1 : ℕ) : ℤ) = (x+s*(b : ℤ))+s by push_cast; ring,
        add_pow,Finset.sum_range_succ]
      simp only [Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,mul_one,add_sub_cancel_right]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [difference,shift,linear j k (fun i => s^(k-i) * (k.choose i : ℤ))
      (fun i b => (x+s*(b : ℤ))^i)]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [ih i ((Finset.mem_range.mp hi).trans_le (by omega)),mul_zero]

def valueAt (d : ℕ) (p : ℕ → ℤ) (w B : ℕ) (x : ℤ) (a : ℕ) :=
  expanded d p w B (x + B*(a : ℤ))

private theorem beyond (d : ℕ) (p : ℕ → ℤ) (w B : ℕ) (x : ℤ)
    (j : ℕ) (large : d < j) (a : ℕ) : difference j (valueAt d p w B x) a = 0 := by
  have eq : valueAt d p w B x = fun b =>
      ∑ i ∈ Finset.range B, (2 : ℤ)^(w*i) * poly d p ((x+i) + B*(b : ℤ)) := by
    funext b
    rw [valueAt,expanded_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [add_right_comm x]
  rw [eq,linear j B (fun i => (2 : ℤ)^(w*i)) (fun i b => poly d p ((x+i) + B*(b : ℤ)))]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold poly
  rw [linear j (d+1) p (fun k b => ((x+i) + B*(b : ℤ))^k)]
  refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun k hk => ?_))
  have lt : k < d+1 := Finset.mem_range.mp hk
  rw [vanish _ _ j k (by omega),mul_zero]

/-- A parallel update reads the old higher difference. This is what
an ascending in-place traversal does. The top entry stays fixed. -/
def advance (d : ℕ) (row : ℕ → ℤ) (j : ℕ) :=
  if j < d then row j + row (j+1) else row j

def rowAt (d : ℕ) (p : ℕ → ℤ) (w B : ℕ) (x : ℤ) (a j : ℕ) :=
  difference j (valueAt d p w B x) a

theorem advance_eq (d : ℕ) (p : ℕ → ℤ) (w B : ℕ) (x : ℤ) (a : ℕ) :
    advance d (rowAt d p w B x a) = rowAt d p w B x (a+1) := by
  funext j
  unfold advance rowAt
  rw [change_one]
  split
  · ring
  · have h := beyond d p w B x (j+1) (by omega) a
    rw [change_one] at h
    omega

def countBlocks (d : ℕ) : ℕ → (ℕ → ℤ) → ℕ
  | 0, _ => 0
  | n+1, row => ones (row 0).toNat + countBlocks d n (advance d row)

/-- With exact integer operations, count the head before each update.
The scalar prefix, if any, has already been removed from x. -/
theorem countBlocks_eq (d : ℕ) (p : ℕ → ℤ) (w B : ℕ) (x : ℤ) (n : ℕ)
    (fit : ∀ a < n, ∀ i < B, 0 ≤ poly d p (x+B*(a : ℤ)+i) ∧
      poly d p (x+B*(a : ℤ)+i) < 2^w) :
    countBlocks d n (rowAt d p w B x 0) =
      ∑ a ∈ Finset.range n, ∑ i ∈ Finset.range B, ones (poly d p (x+B*(a : ℤ)+i)).toNat := by
  have run (m b : ℕ) (bound : b+m ≤ n) :
      countBlocks d m (rowAt d p w B x b) =
        ∑ a ∈ Finset.range m, ∑ i ∈ Finset.range B,
          ones (poly d p (x+B*((b+a : ℕ) : ℤ)+i)).toNat := by
    induction m generalizing b with
    | zero => simp [countBlocks]
    | succ m ih =>
      rw [countBlocks,advance_eq,ih (b+1) (by omega)]
      conv_rhs => rw [Finset.sum_range_succ',add_comm]
      change ones (expanded d p w B (x+B*(b : ℤ))).toNat + _ = _
      rw [expanded_ones _ _ _ _ _ (fit b (by omega))]
      simp only [Nat.add_zero,show ∀ a : ℕ, b+1+a = b+(a+1) by intro a; omega]
  simpa only [Nat.zero_add] using run n 0 (by omega)

/-- Combine opposite signs before counting the remaining bits. The
whole right side uses valuations of the normalized values and one
forward-difference computation for all unpaired copies. -/
theorem inspections_eq (d : ℕ) (p : ℕ → ℤ) (w B : ℕ) (x : ℤ) (n W e pairs singles : ℕ)
    (fit : ∀ a < n, ∀ i < B, 0 < poly d p (x+B*(a : ℤ)+i) ∧
      poly d p (x+B*(a : ℤ)+i) < 2^w ∧
      2^e * (poly d p (x+B*(a : ℤ)+i)).toNat ≤ 2^W) :
    let f := fun a i : ℕ => (poly d p (x+B*(a : ℤ)+i)).toNat
    (∑ a ∈ Finset.range n, ∑ i ∈ Finset.range B,
      ((pairs+singles)*inspection W (2^e * f a i : ℕ) +
        pairs*inspection W (-((2^e * f a i : ℕ) : ℤ)))) =
      (∑ a ∈ Finset.range n, pairs * ((W+2)*B -
        ((∑ i ∈ Finset.range B, valuation (f a i)) + B*e))) +
      singles * countBlocks d n (rowAt d p w B x 0) := by
  intro f
  have fields (a : ℕ) (ha : a < n) (i : ℕ) (hi : i < B) :
      0 ≤ poly d p (x+B*(a : ℤ)+i) ∧ poly d p (x+B*(a : ℤ)+i) < 2^w :=
    ⟨(fit a ha i hi).1.le,(fit a ha i hi).2.1⟩
  rw [countBlocks_eq d p w B x n fields,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ok (i : ℕ) (hi : i < B) : 0 < f a i ∧ 2^e * f a i ≤ 2^W ∧ f a i < 2^w := by
    obtain ⟨pos,up,le⟩ := fit a (Finset.mem_range.mp ha) i hi
    have cast : (f a i : ℤ) = poly d p (x+B*(a : ℤ)+i) := Int.toNat_of_nonneg pos.le
    refine ⟨by omega,le,?_⟩
    exact_mod_cast cast.trans_lt up
  have width : ∀ y ∈ (List.range B).map (f a), y < 2^w := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact (ok i (List.mem_range.mp hi)).2.2
  rw [inspection_packed W pairs singles e w B (f a) ok,ones_pack _ _ width,
    List.map_map,sum_range_list] <;> rfl

end HasseCounting.Stack.Minor.Packing
