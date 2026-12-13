import Std

namespace Peter.CoupledSuffix
variable {V : Type}

def outside (inside : V → Bool) (x : V) : Bool := !(inside x)

/-- Any interior label has at most d exterior labels preceding it. -/
def Budget (inside : V → Bool) (d : Nat) (w : List V) : Prop :=
  ∀ p a q, w = p ++ a :: q → inside a = true →
    (p.filter (outside inside)).length ≤ d

def split (inside : V → Bool) : Nat → List V → List V × List V
  | _, [] => ([], [])
  | d, x :: xs =>
    if inside x then
      let y := split inside d xs
      (x :: y.1, y.2)
    else
      match d with
      | 0 => ([], x :: xs)
      | d + 1 =>
        let y := split inside d xs
        (x :: y.1, y.2)

theorem split_join (inside : V → Bool) (d : Nat) (xs : List V) :
    (split inside d xs).1 ++ (split inside d xs).2 = xs := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    cases hx : inside x <;> cases d <;> simp [split, hx, ih]

theorem split_outside_first (inside : V → Bool) (d : Nat) (xs : List V) :
    (split inside d xs).1.filter (outside inside) =
      (xs.filter (outside inside)).take d := by
  induction xs generalizing d with
  | nil => cases d <;> rfl
  | cons x xs ih =>
    cases hx : inside x <;> cases d <;> simp [split, outside, hx, ih]

theorem split_outside_second (inside : V → Bool) (d : Nat) (xs : List V) :
    (split inside d xs).2.filter (outside inside) =
      (xs.filter (outside inside)).drop d := by
  induction xs generalizing d with
  | nil => cases d <;> rfl
  | cons x xs ih =>
    cases hx : inside x <;> cases d <;> simp [split, outside, hx, ih]

private theorem mem_factor (a : V) (xs : List V) (h : a ∈ xs) :
    ∃ p q, xs = p ++ a :: q := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    cases h with
    | inl he =>
      subst x
      exact ⟨[], xs, rfl⟩
    | inr h =>
      obtain ⟨p, q, hp⟩ := ih h
      exact ⟨x :: p, q, congrArg (List.cons x) hp⟩

private theorem budget_tail_inside (inside : V → Bool) (d : Nat)
    (x : V) (xs : List V) (hx : inside x = true)
    (h : Budget inside d (x :: xs)) : Budget inside d xs := by
  intro p a q hp ha
  have z := h (x :: p) a q (congrArg (List.cons x) hp) ha
  simpa [outside, hx] using z

private theorem budget_tail_outside (inside : V → Bool) (d : Nat)
    (x : V) (xs : List V) (hx : inside x = false)
    (h : Budget inside (d+1) (x :: xs)) : Budget inside d xs := by
  intro p a q hp ha
  have z := h (x :: p) a q (congrArg (List.cons x) hp) ha
  simp [outside, hx] at z
  exact z

private theorem no_inside_after_exhaustion (inside : V → Bool) (x : V)
    (xs : List V) (hx : inside x = false) (h : Budget inside 0 (x :: xs)) :
    ∀ a ∈ x :: xs, inside a = false := by
  intro a ha
  simp only [List.mem_cons] at ha
  cases ha with
  | inl he => rwa [he]
  | inr ha =>
    cases hc : inside a with
    | false => rfl
    | true =>
      obtain ⟨p, q, hp⟩ := mem_factor a xs ha
      have hz := h (x :: p) a q (congrArg (List.cons x) hp) hc
      simp [outside, hx] at hz

private theorem filter_all_outside (inside : V → Bool) (xs : List V)
    (h : ∀ a ∈ xs, inside a = false) : xs.filter (outside inside) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hh : ∀ a ∈ xs, inside a = false := fun a ha => h a (by simp [ha])
    simpa [outside, hx] using ih hh

theorem split_only_outside_suffix (inside : V → Bool) (d : Nat) (xs : List V)
    (h : Budget inside d xs) :
    ∀ a ∈ (split inside d xs).2, inside a = false := by
  induction xs generalizing d with
  | nil => simp [split]
  | cons x xs ih =>
    cases hx : inside x with
    | true =>
      simpa [split, hx] using ih d (budget_tail_inside inside d x xs hx h)
    | false =>
      cases d with
      | zero =>
        simpa [split, hx] using no_inside_after_exhaustion inside x xs hx h
      | succ d =>
        simpa [split, hx] using ih d (budget_tail_outside inside d x xs hx h)

theorem exact_suffix (inside : V → Bool) (d : Nat) (xs : List V)
    (h : Budget inside d xs) :
    (split inside d xs).2 = (xs.filter (outside inside)).drop d := by
  rw [← split_outside_second inside d xs]
  exact (filter_all_outside inside _ (split_only_outside_suffix inside d xs h)).symm

theorem truncate_reconstruct (inside : V → Bool) (d : Nat) (xs : List V)
    (h : Budget inside d xs) :
    (split inside d xs).1 ++ (xs.filter (outside inside)).drop d = xs := by
  rw [← exact_suffix inside d xs h]
  exact split_join inside d xs

private theorem filter_inside_nil (inside : V → Bool) (xs : List V)
    (h : ∀ a ∈ xs, inside a = false) : xs.filter inside = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hh : ∀ a ∈ xs, inside a = false := fun a ha => h a (by simp [ha])
    simp [hx, ih hh]

theorem preserve_interior_word (inside : V → Bool) (d : Nat) (xs : List V)
    (h : Budget inside d xs) :
    (split inside d xs).1.filter inside = xs.filter inside := by
  have k := congrArg (List.filter inside) (split_join inside d xs)
  simpa [List.filter_append,
    filter_inside_nil inside _ (split_only_outside_suffix inside d xs h)] using k

/-- The labels occur once, and no smaller poset element occurs later. -/
def Legal (lt : V → V → Prop) (w : List V) : Prop :=
  w.Pairwise (fun x y => x ≠ y ∧ ¬ lt y x)

/-- The finite-poset maximum incomparable degree, in a list-bound form. -/
def DegreeBound (lt : V → V → Prop) (d : Nat) : Prop :=
  ∀ a (w : List V), w.Pairwise (fun x y => x ≠ y) →
    (∀ b ∈ w, b ≠ a ∧ ¬ lt b a ∧ ¬ lt a b) → w.length ≤ d

/-- Natural labeling across the split: no exterior element lies below an interior one. -/
def NaturalSplit (inside : V → Bool) (lt : V → V → Prop) : Prop :=
  ∀ a b, inside a = true → inside b = false → ¬ lt b a

theorem budget_from_degree (inside : V → Bool) (lt : V → V → Prop) (d : Nat)
    (w : List V) (hn : NaturalSplit inside lt) (hd : DegreeBound lt d)
    (hw : Legal lt w) : Budget inside d w := by
  intro p a q he ha
  rw [he] at hw
  have hp := List.pairwise_append.mp hw
  have hdist : p.Pairwise (fun x y => x ≠ y) := hp.1.imp (fun h => h.1)
  apply hd a (p.filter (outside inside)) (hdist.filter _)
  intro b hb
  have hmem := List.mem_filter.mp hb
  have pair := hp.2.2 b hmem.1 a (by simp)
  have hbf : inside b = false := by
    cases hcb : inside b with
    | false => rfl
    | true =>
      have hz := hmem.2
      simp [outside, hcb] at hz
  exact ⟨pair.1, hn a b ha hbf, pair.2⟩

theorem legal_split_prefix (inside : V → Bool) (lt : V → V → Prop) (d : Nat)
    (w : List V) (hw : Legal lt w) : Legal lt (split inside d w).1 := by
  have h := (split_join inside d w).symm ▸ hw
  exact (List.pairwise_append.mp h).1

theorem reconstruct_legal (inside : V → Bool) (lt : V → V → Prop)
    (hn : NaturalSplit inside lt) (u t : List V)
    (hu : Legal lt u) (ht : ∀ b ∈ t, inside b = false)
    (hbt : Legal lt ((u.filter (outside inside)) ++ t)) :
    Legal lt (u ++ t) := by
  have hb := List.pairwise_append.mp hbt
  apply List.pairwise_append.mpr
  refine ⟨hu, hb.2.1, ?_⟩
  intro a ha b hbmem
  cases hca : inside a with
  | false =>
    exact hb.2.2 a (List.mem_filter.mpr ⟨ha, by simp [outside, hca]⟩) b hbmem
  | true =>
    refine ⟨?_, hn a b hca (ht b hbmem)⟩
    intro he
    rw [he, ht b hbmem] at hca
    contradiction

theorem reconstruct_interior (inside : V → Bool) (u t : List V)
    (ht : ∀ b ∈ t, inside b = false) : (u ++ t).filter inside = u.filter inside := by
  rw [List.filter_append, filter_inside_nil inside _ ht, List.append_nil]

def CompleteInside (inside : V → Bool) (w : List V) : Prop :=
  ∀ a, inside a = true → a ∈ w

def Fiber (inside : V → Bool) (lt : V → V → Prop) (beta : List V) :=
  {w : List V // Legal lt w ∧ w.filter (outside inside) = beta ∧ CompleteInside inside w}

def CutFiber (inside : V → Bool) (lt : V → V → Prop) (d : Nat) (beta : List V) :=
  Fiber inside lt (beta.take d)

def cutFiber (inside : V → Bool) (lt : V → V → Prop) (d : Nat)
    (beta : List V) (hn : NaturalSplit inside lt) (hd : DegreeBound lt d)
    (w : Fiber inside lt beta) : CutFiber inside lt d beta := by
  have h := budget_from_degree inside lt d w.val hn hd w.property.1
  refine ⟨(split inside d w.val).1, legal_split_prefix inside lt d w.val w.property.1, ?_, ?_⟩
  · rw [split_outside_first, w.property.2.1]
  · intro a ha
    have hh : a ∈ ((split inside d w.val).1.filter inside) := by
      rw [preserve_interior_word inside d w.val h]
      exact List.mem_filter.mpr ⟨w.property.2.2 a ha, ha⟩
    exact (List.mem_filter.mp hh).1

private theorem tail_outside (inside : V → Bool) (d : Nat) (beta : List V)
    (hb : ∀ b ∈ beta, inside b = false) :
    ∀ b ∈ beta.drop d, inside b = false := by
  intro b h
  apply hb b
  rw [← List.take_append_drop d beta]
  exact List.mem_append.mpr (Or.inr h)

def uncutFiber (inside : V → Bool) (lt : V → V → Prop) (d : Nat)
    (beta : List V) (hn : NaturalSplit inside lt) (hbeta : Legal lt beta)
    (hb : ∀ b ∈ beta, inside b = false)
    (u : CutFiber inside lt d beta) : Fiber inside lt beta := by
  have ht := tail_outside inside d beta hb
  have hbt : Legal lt ((u.val.filter (outside inside)) ++ beta.drop d) := by
    rw [u.property.2.1, List.take_append_drop]
    exact hbeta
  refine ⟨u.val ++ beta.drop d, reconstruct_legal inside lt hn _ _ u.property.1 ht hbt, ?_, ?_⟩
  · rw [List.filter_append, u.property.2.1, filter_all_outside inside _ ht, List.take_append_drop]
  · intro a ha
    exact List.mem_append.mpr (Or.inl (u.property.2.2 a ha))

theorem uncut_after_cut (inside : V → Bool) (lt : V → V → Prop) (d : Nat)
    (beta : List V) (hn : NaturalSplit inside lt) (hd : DegreeBound lt d)
    (hbeta : Legal lt beta) (hb : ∀ b ∈ beta, inside b = false)
    (w : Fiber inside lt beta) :
    uncutFiber inside lt d beta hn hbeta hb
      (cutFiber inside lt d beta hn hd w) = w := by
  apply Subtype.ext
  change (split inside d w.val).1 ++ beta.drop d = w.val
  have h := truncate_reconstruct inside d w.val (budget_from_degree inside lt d w.val hn hd w.property.1)
  rw [w.property.2.1] at h
  exact h

theorem cut_after_uncut (inside : V → Bool) (lt : V → V → Prop) (d : Nat)
    (beta : List V) (hn : NaturalSplit inside lt) (hd : DegreeBound lt d)
    (hbeta : Legal lt beta) (hb : ∀ b ∈ beta, inside b = false)
    (u : CutFiber inside lt d beta) :
    cutFiber inside lt d beta hn hd (uncutFiber inside lt d beta hn hbeta hb u) = u := by
  let w := uncutFiber inside lt d beta hn hbeta hb u
  apply Subtype.ext
  change (split inside d w.val).1 = u.val
  have h := truncate_reconstruct inside d w.val (budget_from_degree inside lt d w.val hn hd w.property.1)
  rw [w.property.2.1] at h
  exact List.append_cancel_right h

theorem preserve_fiber_interior (inside : V → Bool) (lt : V → V → Prop) (d : Nat)
    (beta : List V) (hn : NaturalSplit inside lt) (hd : DegreeBound lt d)
    (w : Fiber inside lt beta) :
    (cutFiber inside lt d beta hn hd w).val.filter inside = w.val.filter inside :=
  preserve_interior_word inside d w.val (budget_from_degree inside lt d w.val hn hd w.property.1)

/-- Pair-order statistics are predicates on the literal interior word. -/
theorem preserve_fiber_statistic (inside : V → Bool) (lt : V → V → Prop) (d : Nat)
    (beta : List V) (hn : NaturalSplit inside lt) (hd : DegreeBound lt d)
    (w : Fiber inside lt beta) (p : List V → Bool) :
    p ((cutFiber inside lt d beta hn hd w).val.filter inside) =
      p (w.val.filter inside) :=
  congrArg p (preserve_fiber_interior inside lt d beta hn hd w)

private theorem countP_flatMap {X Y : Type} (r : Y → Bool) (l : List X)
    (f : X → List Y) :
    (l.flatMap f).countP r = (l.map (fun x => (f x).countP r)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.countP_append, ih]

private theorem countP_constant_fold {X Y : Type} (r : Y → Bool) (l : List X)
    (f : X → List Y) (k : Nat) (h : ∀ x ∈ l, (f x).countP r = k) :
    (l.flatMap f).countP r = l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.countP_append, h x (by simp),
      ih (fun y hy => h y (by simp [hy])), List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Exact grouping of exterior extensions by retained type. Every statistic on the
interior uses the same bucket cardinality, including the constant true statistic. -/
theorem grouped_fiber_count {T : Type} (inside : V → Bool)
    (types : List T) (betas : T → List (List V)) (localWords : T → List (List V))
    (d : Nat) (p : List V → Bool)
    (hout : ∀ t ∈ types, ∀ beta ∈ betas t, ∀ b ∈ beta, inside b = false) :
    (types.flatMap (fun t =>
       (betas t).flatMap (fun beta => (localWords t).map (fun u => u ++ beta.drop d)))).countP
        (fun w => p (w.filter inside)) =
    (types.map (fun t => (betas t).length * (localWords t).countP
       (fun u => p (u.filter inside)))).sum := by
  rw [countP_flatMap]
  have aux : ∀ t ∈ types,
      ((betas t).flatMap
        (fun beta => (localWords t).map (fun u => u ++ beta.drop d))).countP
            (fun w => p (w.filter inside)) =
      (betas t).length * (localWords t).countP (fun u => p (u.filter inside)) := by
    intro t ht
    apply countP_constant_fold
    intro beta hb
    rw [List.countP_map]
    have ht := tail_outside inside d beta (hout t ht beta hb)
    have eqP : ((fun w => p (w.filter inside)) ∘ (fun u => u ++ beta.drop d)) =
        (fun u => p (u.filter inside)) := by
      funext u
      exact congrArg p (reconstruct_interior inside u _ ht)
    rw [eqP]
  congr 1
  exact List.map_congr_left aux

#print axioms preserve_fiber_statistic
#print axioms grouped_fiber_count

#print axioms uncut_after_cut
#print axioms cut_after_uncut
#print axioms preserve_fiber_interior

#print axioms budget_from_degree
#print axioms reconstruct_legal

#print axioms split_outside_first
#print axioms truncate_reconstruct
#print axioms preserve_interior_word
end Peter.CoupledSuffix
