import MathProofs.HasseJump.AnchorCount

/-! # Creating the dummy and private predecessors from unary item sizes

An item is (source,destination,size). Destination K is the sink.
The input is (K,p,T,items). The first anchor pays the shift T.
-/

namespace HasseJump.AnchorOrder
open HasseTreedepth Param

abbrev Item := ℕ × ℕ × ℕ
abbrev Request := ℕ × ℕ × ℕ × List Item

def beta (es : List Item) (i : ℕ) :=
  (es.map fun e => bif decide (e.2.1 ≤ i) then e.2.2 else 0).sum

def padding (w : Request) (i : ℕ) :=
  bif decide (i = 0) then w.2.1 - w.2.2.1 - 1 - beta w.2.2.2 0
  else w.2.1 - 1 - (beta w.2.2.2 i - beta w.2.2.2 (i-1))

def amount (w : Request) (i : ℕ) :=
  bif decide (i < w.1) then padding w i
  else (w.2.2.2.getD (i-w.1) (0,0,0)).2.2 - 1

def copies (i m : ℕ) := (List.range m).map fun _ => i

def expand (w : Request) : Data :=
  (w.1,w.2.2.2.map fun e => (e.1,e.2.1),
    (List.range (w.1 + w.2.2.2.length)).flatMap fun i => copies i (amount w i))

theorem beta_mono (es : List Item) {i j : ℕ} (le : i ≤ j) : beta es i ≤ beta es j := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    unfold beta at ih ⊢
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    refine Nat.add_le_add ?_ ih
    by_cases h : e.2.1 ≤ i
    · rw [decide_eq_true h,decide_eq_true (h.trans le),Bool.cond_true,Bool.cond_true]
    · rw [decide_eq_false h,Bool.cond_false]
      exact Nat.zero_le _

/-- Integer subtraction followed by truncation at zero, including the
distinguished first anchor. Only indices below K are used as anchors. -/
theorem padding_eq (w : Request) (i : ℕ) :
    padding w i = ((w.2.1 : ℤ) - 1 -
      (if i = 0 then (w.2.2.1 : ℤ) else 0) -
      ((beta w.2.2.2 i : ℤ) - (if i = 0 then 0 else (beta w.2.2.2 (i-1) : ℤ)))).toNat := by
  by_cases h : i = 0
  · subst i
    rw [padding,decide_eq_true rfl,Bool.cond_true,ite_eq_left rfl,ite_eq_left rfl]
    omega
  · have le := beta_mono w.2.2.2 (Nat.sub_le i 1)
    rw [padding,decide_eq_false h,Bool.cond_false,ite_eq_right h,ite_eq_right h]
    omega

private theorem copies_filter (i j n : ℕ) :
    ((copies j n).filter fun v => decide (v = i)).length = if j = i then n else 0 := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    unfold copies at ih ⊢
    rw [List.range_succ,List.map_append,List.filter_append,List.length_append,ih]
    by_cases h : j = i <;> simp [h]

private theorem frequency (f : ℕ → ℕ) (i n : ℕ) :
    (((List.range n).flatMap fun j => copies j (f j)).filter fun v => decide (v = i)).length =
      if i < n then f i else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.filter_append,
      List.length_append,ih,copies_filter]
    by_cases h : n = i
    · subst n
      simp
    · split_ifs <;> omega

theorem cutoff_expand (w : Request) : cutoff (expand w) = w.1 + w.2.2.2.length := by
  simp only [cutoff,expand,List.length_map]

theorem owner_frequency (w : Request) (i : ℕ) :
    ((expand w).2.2.filter fun v => decide (v = i)).length =
      if i < cutoff (expand w) then amount w i else 0 := by
  rw [cutoff_expand]
  exact frequency (amount w) i _

theorem dummy_count (w : Request) (i : Fin w.1) :
    ((expand w).2.2.filter fun v => decide (v = i.val)).length = padding w i.val := by
  have h : i.val < cutoff (expand w) := by rw [cutoff_expand]; omega
  rw [owner_frequency,ite_eq_left h,amount,decide_eq_true i.isLt,Bool.cond_true]

theorem private_count (w : Request) (i : Fin w.2.2.2.length) :
    ((expand w).2.2.filter fun v => decide (v = w.1+i.val)).length =
      (w.2.2.2.get i).2.2 - 1 := by
  have h : w.1+i.val < cutoff (expand w) := by rw [cutoff_expand]; omega
  have a : ¬ w.1+i.val < w.1 := by omega
  rw [owner_frequency,ite_eq_left h,amount,decide_eq_false a,Bool.cond_false,
    Nat.add_sub_cancel_left,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,
    Option.getD_some] <;> rfl

end HasseJump.AnchorOrder
