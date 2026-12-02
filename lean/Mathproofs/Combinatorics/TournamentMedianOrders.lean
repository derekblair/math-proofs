import Mathproofs.Combinatorics.TournamentFourCoreWindow

/-! Maximum-forward orders and interval feedback for actual tournaments. -/

namespace Sumner.MedianOrders

open Sumner.FourCore (WindowJob Fits Allocation total alloc_of_capped_window)

variable {V : Type*} [DecidableEq V]

/-- The actual arc relation has exactly one direction between distinct
    vertices and no loops. This avoids depending on another draft branch. -/
structure Tournament (A : V → V → Prop) : Prop where
  irrefl (x : V) : ¬ A x x
  asymm {x y : V} : A x y → ¬ A y x
  complete {x y : V} : x ≠ y → A x y ∨ A y x

def inPool (A : V → V → Prop) [DecidableRel A] (s : Finset V) (v : V) :=
  s.filter fun x => A x v

def outPool (A : V → V → Prop) [DecidableRel A] (s : Finset V) (v : V) :=
  s.filter fun x => A v x
variable (A : V → V → Prop) [DecidableRel A]

def toCount (x : V) (xs : List V) : ℕ :=
  (xs.filter (fun y => decide (A y x))).length

def fromCount (x : V) (xs : List V) : ℕ :=
  (xs.filter (fun y => decide (A x y))).length

def cross : List V → List V → ℕ
  | [], _ => 0
  | x :: xs, ys => fromCount A x ys + cross xs ys

def forward : List V → ℕ
  | [] => 0
  | x :: xs => fromCount A x xs + forward xs

/-- A maximum among all orders of the exact same vertices. -/
def MaxForward (xs : List V) : Prop :=
  ∀ ys, ys.Perm xs → forward A ys ≤ forward A xs

theorem exists_maxForward (s : Finset V) :
    ∃ xs : List V, xs.Perm s.toList ∧ MaxForward A xs := by
  classical
  let orders := s.toList.permutations.toFinset
  have hns : orders.Nonempty :=
    ⟨s.toList, List.mem_toFinset.mpr (List.mem_permutations.mpr (List.Perm.refl _))⟩
  obtain ⟨xs,hx,hmax⟩ := Finset.exists_max_image orders (forward A) hns
  have hx' : xs.Perm s.toList := List.mem_permutations.mp (List.mem_toFinset.mp hx)
  exact ⟨xs,hx', fun ys hy => hmax ys
    (List.mem_toFinset.mpr (List.mem_permutations.mpr (hy.trans hx')))⟩

/-- The maximizing order has no duplicate vertices and represents exactly
    the vertex set supplied to the tournament. -/
theorem exists_simple_maxForward (s : Finset V) :
    ∃ xs : List V, xs.Nodup ∧ xs.Perm s.toList ∧ MaxForward A xs := by
  obtain ⟨xs,hp,hm⟩ := exists_maxForward A s
  exact ⟨xs,hp.symm.nodup (Finset.nodup_toList s),hp,hm⟩

private theorem from_append (x : V) (xs ys : List V) :
    fromCount A x (xs ++ ys) = fromCount A x xs + fromCount A x ys := by
  simp [fromCount, List.filter_append]

private theorem to_append (x : V) (xs ys : List V) :
    toCount A x (xs ++ ys) = toCount A x xs + toCount A x ys := by
  simp [toCount, List.filter_append]

private theorem cross_append_left (xs ys zs : List V) :
    cross A (xs ++ ys) zs = cross A xs zs + cross A ys zs := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih => simp [cross, ih, Nat.add_assoc]

private theorem cross_append_right (xs ys zs : List V) :
    cross A xs (ys ++ zs) = cross A xs ys + cross A xs zs := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    simp only [cross, from_append, ih]
    omega

private theorem forward_append (xs ys : List V) :
    forward A (xs ++ ys) = forward A xs + forward A ys + cross A xs ys := by
  induction xs with
  | nil => simp [forward, cross]
  | cons x xs ih =>
    simp only [List.cons_append, forward, cross, from_append, ih]
    omega

private theorem cross_perm_right (xs : List V) {ys zs : List V}
    (p : ys.Perm zs) : cross A xs ys = cross A xs zs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : fromCount A x ys = fromCount A x zs :=
      (List.Perm.filter (fun y => decide (A x y)) p).length_eq
    simp only [cross, h, ih]

private theorem cross_perm_left {xs ys : List V} (p : xs.Perm ys) (zs : List V) :
    cross A xs zs = cross A ys zs := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [cross, ih]
  | swap x y l => simp only [cross]; omega
  | trans p q ihp ihq => exact ihp.trans ihq

/-- Any contiguous interval in a maximum-forward order is maximum on
    its own induced tournament. Cross terms are proved invariant. -/
theorem maxForward_interval (p xs q : List V)
    (h : MaxForward A (p ++ (xs ++ q))) :
    MaxForward A xs := by
  intro ys hy
  have hperm : (p ++ (ys ++ q)).Perm (p ++ (xs ++ q)) :=
    List.Perm.append_left p (List.Perm.append_right q hy)
  have hc := h _ hperm
  simp only [forward_append, cross_append_right,
    cross_perm_left A hy q, cross_perm_right A p hy] at hc
  omega

private theorem count_partition (T : Tournament A) (x : V) (xs : List V)
    (hn : x ∉ xs) : toCount A x xs + fromCount A x xs = xs.length := by
  induction xs with
  | nil => simp [toCount, fromCount]
  | cons y ys ih =>
    have hxy : x ≠ y := fun e => hn (List.mem_cons.mpr (Or.inl e))
    have htail : x ∉ ys := fun hm => hn (List.mem_cons.mpr (Or.inr hm))
    have hh := ih htail
    rcases T.complete hxy with h | h
    · have h' : ¬ A y x := T.asymm h
      simp [toCount,fromCount,h,h'] at hh ⊢ <;> omega
    · have h' : ¬ A x y := T.asymm h
      simp [toCount,fromCount,h,h'] at hh ⊢ <;> omega

private theorem cross_singleton (xs : List V) (x : V) :
    cross A xs [x] = toCount A x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : A y x <;> simp [cross, fromCount, toCount, ih, h] <;> omega

private theorem rotate_endpoint (xs : List V) (x : V) :
    (x :: xs).Perm (xs ++ [x]) := by
  simpa using (List.perm_middle (a := x) (l₁ := xs) (l₂ := [])).symm

/-- The last vertex receives from at least half of its predecessors. -/
theorem maxForward_last (T : Tournament A) (x : V) (xs : List V)
    (hn : x ∉ xs) (h : MaxForward A (xs ++ [x])) :
    xs.length ≤ 2 * toCount A x xs := by
  have hm := h _ (rotate_endpoint xs x)
  have hsum := count_partition A T x xs hn
  have h0 : forward A [x] = 0 := rfl
  rw [forward_append, cross_singleton, h0] at hm
  change fromCount A x xs + forward A xs ≤
      forward A xs + 0 + toCount A x xs at hm
  omega

/-- The first vertex sends to at least half of its successors. -/
theorem maxForward_first (T : Tournament A) (x : V) (xs : List V)
    (hn : x ∉ xs) (h : MaxForward A (x :: xs)) :
    xs.length ≤ 2 * fromCount A x xs := by
  have hm := h _ (rotate_endpoint xs x).symm
  have hsum := count_partition A T x xs hn
  have h0 : forward A [x] = 0 := rfl
  rw [forward_append, cross_singleton, h0] at hm
  change forward A xs + 0 + toCount A x xs ≤
      fromCount A x xs + forward A xs at hm
  omega

/-- Backward exterior bound for an anchor x in a selected interval. The
    list ex precedes the window; known is precisely the earlier portion of
    the window, not just its used vertices. The input order is the actual
    global maximum-forward order, not a symbolic tournament word. -/
theorem left_exterior_feedback (T : Tournament A) (p ex known q : List V) (x : V)
    (h : MaxForward A (p ++ (((ex ++ known) ++ [x]) ++ q)))
    (hn : x ∉ ex ++ known) :
    (ex.length : ℤ) - (2 * (toCount A x known : ℤ) - (known.length : ℤ)) ≤
      2 * (toCount A x ex : ℤ) := by
  have hmid := maxForward_interval A p ((ex ++ known) ++ [x]) q h
  have hm := maxForward_last A T x (ex ++ known) hn hmid
  rw [List.length_append, to_append A] at hm
  omega

/-- Forward exterior bound, with known containing all window positions
    strictly after the anchor. -/
theorem right_exterior_feedback (T : Tournament A) (p known ex q : List V) (x : V)
    (h : MaxForward A (p ++ ((x :: (known ++ ex)) ++ q)))
    (hn : x ∉ known ++ ex) :
    (ex.length : ℤ) - (2 * (fromCount A x known : ℤ) - (known.length : ℤ)) ≤
      2 * (fromCount A x ex : ℤ) := by
  have hmid := maxForward_interval A p (x :: (known ++ ex)) q h
  have hm := maxForward_first A T x (known ++ ex) hn hmid
  rw [List.length_append, from_append A] at hm
  omega

private theorem pool_filter_eq (P : V → Prop) [DecidablePred P] (xs : List V) :
    (xs.filter (fun y => decide (P y))).toFinset = xs.toFinset.filter P := by
  exact Finset.ext (fun y => by simp [List.toFinset_filter])

private theorem card_in_pool (x : V) (xs : List V) (hn : xs.Nodup) :
    (inPool A xs.toFinset x).card = toCount A x xs := by
  rw [inPool, ← pool_filter_eq]
  exact List.toFinset_card_of_nodup (List.Nodup.filter (fun y => decide (A y x)) hn)

private theorem card_out_pool (x : V) (xs : List V) (hn : xs.Nodup) :
    (outPool A xs.toFinset x).card = fromCount A x xs := by
  rw [outPool, ← pool_filter_eq]
  exact List.toFinset_card_of_nodup (List.Nodup.filter (fun y => decide (A x y)) hn)

/-- A selected left-window certificate supplies compatible seats in the
    actual finset used by the allocator, not an interval multiplicity. -/
theorem left_exterior_finset_feedback (T : Tournament A) (p ex known q : List V) (x : V)
    (h : MaxForward A (p ++ (((ex ++ known) ++ [x]) ++ q)))
    (hn : x ∉ ex ++ known) (he : ex.Nodup) :
    (ex.length : ℤ) - (2 * (toCount A x known : ℤ) - (known.length : ℤ)) ≤
      2 * ((inPool A ex.toFinset x).card : ℤ) := by
  rw [card_in_pool A x ex he]
  exact left_exterior_feedback A T p ex known q x h hn

/-- A selected right-window certificate supplies compatible seats in the
    actual finset used by the allocator. -/
theorem right_exterior_finset_feedback (T : Tournament A) (p known ex q : List V) (x : V)
    (h : MaxForward A (p ++ ((x :: (known ++ ex)) ++ q)))
    (hn : x ∉ known ++ ex) (he : ex.Nodup) :
    (ex.length : ℤ) - (2 * (fromCount A x known : ℤ) - (known.length : ℤ)) ≤
      2 * ((outPool A ex.toFinset x).card : ℤ) := by
  rw [card_out_pool A x ex he]
  exact right_exterior_feedback A T p known ex q x h hn

/-- For a chosen left-window witness, the supplied job/anchor correspondence
    is the only geometric input; numeric exterior feedback is derived. -/
theorem left_window_allocation (T : Tournament A) (order ex : List V)
    (hm : MaxForward A order) (hs : order.Nodup)
    (e : ℤ) (js : List (WindowJob V))
    (valid : ∀ j ∈ js, j.valid)
    (certificate : Fits e (js.map WindowJob.cap))
    (width : (ex.length : ℤ) = 2 * (total js : ℤ) + e)
    (seated : ∀ j ∈ js, ∃ (p known q : List V) (x : V),
      order = p ++ (((ex ++ known) ++ [x]) ++ q) ∧
      j.pool = inPool A ex.toFinset x ∧
      (j.credit : ℤ) = 2 * (toCount A x known : ℤ) - (known.length : ℤ)) :
    ∃ U, Allocation js U := by
  apply alloc_of_capped_window e (ex.length : ℤ) js valid certificate width
  intro j hj
  obtain ⟨p,known,q,x,ho,hpool,hcred⟩ := seated j hj
  rw [ho] at hs
  have hi : ((ex ++ known) ++ [x]).Nodup := hs.of_append_right.of_append_left
  have hj' : (x :: (ex ++ known)).Nodup := (rotate_endpoint (ex ++ known) x).symm.nodup hi
  rw [hpool,hcred]
  exact left_exterior_finset_feedback A T p ex known q x (ho ▸ hm)
    hj'.notMem hj'.of_cons.of_append_left

/-- Corresponding right-window allocation from a selected witness. -/
theorem right_window_allocation (T : Tournament A) (order ex : List V)
    (hm : MaxForward A order) (hs : order.Nodup)
    (e : ℤ) (js : List (WindowJob V))
    (valid : ∀ j ∈ js, j.valid)
    (certificate : Fits e (js.map WindowJob.cap))
    (width : (ex.length : ℤ) = 2 * (total js : ℤ) + e)
    (seated : ∀ j ∈ js, ∃ (p known q : List V) (x : V),
      order = p ++ ((x :: (known ++ ex)) ++ q) ∧
      j.pool = outPool A ex.toFinset x ∧
      (j.credit : ℤ) = 2 * (fromCount A x known : ℤ) - (known.length : ℤ)) :
    ∃ U, Allocation js U := by
  apply alloc_of_capped_window e (ex.length : ℤ) js valid certificate width
  intro j hj
  obtain ⟨p,known,q,x,ho,hpool,hcred⟩ := seated j hj
  rw [ho] at hs
  have hi : (x :: (known ++ ex)).Nodup := hs.of_append_right.of_append_left
  rw [hpool,hcred]
  exact right_exterior_finset_feedback A T p known ex q x (ho ▸ hm)
    hi.notMem hi.of_cons.of_append_right

#print axioms Sumner.MedianOrders.exists_maxForward
#print axioms Sumner.MedianOrders.exists_simple_maxForward
#print axioms Sumner.MedianOrders.maxForward_interval
#print axioms Sumner.MedianOrders.maxForward_last
#print axioms Sumner.MedianOrders.maxForward_first
#print axioms Sumner.MedianOrders.left_exterior_feedback
#print axioms Sumner.MedianOrders.right_exterior_feedback

#print axioms Sumner.MedianOrders.left_exterior_finset_feedback
#print axioms Sumner.MedianOrders.right_exterior_finset_feedback
#print axioms Sumner.MedianOrders.left_window_allocation
#print axioms Sumner.MedianOrders.right_window_allocation

end Sumner.MedianOrders
