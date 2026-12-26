import MathProofs.HasseJump.CountTemplate

/-! # Reading the initial weak order from one target

Neither attachment can change the level code of the parent. For a
duplicate-free bag, compressing the target code therefore gives the
only candidate order. This identity also applies to unattainable rows.
-/

namespace HasseJump.CountProgram.Guarded
open Builder Sheets SignedBags URMTreewidth
open scoped Classical
noncomputable section

private theorem flat_empty {α β : Type} (xs : List α) (f : α → List β)
    (h : ∀ x ∈ xs, f x = []) : xs.flatMap f = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    rw [List.flatMap_cons,a,ih b,List.nil_append]

private theorem flat_one {α β : Type} (xs : List α) (f : α → List β) (a : α)
    (nd : xs.Nodup) (mem : a ∈ xs) (off : ∀ x, x ≠ a → f x = []) :
    xs.flatMap f = f a := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    by_cases eq : x = a
    · subst x
      have e := flat_empty xs f (fun y hy => off y (fun u => fresh (u ▸ hy)))
      rw [e,List.append_nil]
    · have ha : a ∈ xs := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      rw [off x eq,List.nil_append,ih tail ha]

variable {V : Type} [DecidableEq V] (b : List V) (r : Row)

def readOrder : WeakOrder b.toFinset :=
  compress b.toFinset fun x => r.1.g.getD (b.idxOf x) 0

theorem readOrder_eq (nd : b.Nodup) (a : WeakOrder b.toFinset)
    (eq : codeL b (rank a) = r.1.g) : readOrder b r = a := by
  rw [readOrder,compress_eq]
  intro x hx y hy
  have h := (codeL_mono b (rank a) nd (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)).1
  rw [eq] at h
  exact h

private theorem only_order {α : Type} (nd : b.Nodup) (f : WeakOrder b.toFinset → List α)
    (off : ∀ a, codeL b (rank a) ≠ r.1.g → f a = []) :
    (orders b).flatMap f = f (readOrder b r) := by
  refine flat_one (orders b) f (readOrder b r) (Finset.nodup_toList _) (by simp [orders]) ?_
  exact fun a ne => off a (fun h => ne (readOrder_eq b r nd a h).symm)

private def Rejects (r : Row) (k : Sink) : Prop :=
  ∀ (s : Row) (d : ℤ), s.1.g ≠ r.1.g → k s d = []

private theorem select_rejects (a c : Names) : Rejects r (selectTerm a c r) := by
  intro s d ne
  have diff : s ≠ r := fun h => ne (congrArg (fun u : Row => u.1.g) h)
  rw [selectTerm,ite_eq_right diff]

private theorem visit_rejects (c : List V) (xs : List Row) (f : Row → Sink)
    (h : ∀ t, Rejects r (f t)) : Rejects r (visit b c xs f) := by
  intro s d ne
  unfold Rejects at h
  unfold visit
  apply flat_empty
  intro t _
  simp only [via]
  split
  · split
    · apply h t
      exact ne
    · rfl
  · rfl

variable [Fintype V] (w : Weight V)

def tipAt (keys : List (V × V)) (E : Arcs V) (a : WeakOrder b.toFinset) : RowLine :=
  let f := rank a
  let T := tied E f
  if Legal (fun _ _ => True) E f then
    mark (localMask keys E f) (selectTerm (1,0) (1,0) r
      (stateOf T b f,SignedDecisions.score w T) (charge a * polarity (cardRel T)))
  else []

theorem tip_single (nd : b.Nodup) (keys : List (V × V)) (E : Arcs V) :
    tip keys w b E r = tipAt b r w keys E (readOrder b r) := by
  refine only_order b r nd (tipAt b r w keys E) ?_
  intro a ne
  simp only [tipAt]
  split
  · unfold selectTerm
    split
    · next h => exact (ne (congrArg (fun u : Row => u.1.g) h)).elim
    · rfl
  · rfl

theorem tip_one (nd : b.Nodup) (keys : List (V × V)) (E : Arcs V) :
    (tip keys w b E r).length ≤ 1 := by
  rw [tip_single b r w nd]
  simp only [tipAt]
  split
  · rw [mark,List.length_map]
    exact select_length _ _ _ _ _
  · exact Nat.zero_le _

def forkAt (rule : Rule V) (c e : List V) (xs ys : List Row) (i j : Row → Names)
    (a : WeakOrder b.toFinset) : Line :=
  let f := rank a
  let T := tied noArcs f
  if Legal rule noArcs f then
    visit b c xs (fun x => visit b e ys fun y => selectTerm (i x) (j y) r)
      (stateOf T b f,SignedDecisions.score w T) (charge a * polarity (cardRel T))
  else []

theorem fork_single (nd : b.Nodup) (rule : Rule V) (c e : List V)
    (xs ys : List Row) (i j : Row → Names) :
    forkLine rule w b c e xs ys i j r = forkAt b r w rule c e xs ys i j (readOrder b r) := by
  have off := visit_rejects b r c xs
    (fun x => visit b e ys fun y => selectTerm (i x) (j y) r)
    (fun x => visit_rejects b r e ys (fun y => selectTerm (i x) (j y) r)
      (fun y => select_rejects r (i x) (j y)))
  unfold Rejects at off
  refine only_order b r nd (forkAt b r w rule c e xs ys i j) ?_
  intro a ne
  simp only [forkAt]
  split
  · apply off
    exact ne
  · rfl

theorem fork_pairs (nd : b.Nodup) (rule : Rule V) (c e : List V)
    (xs ys : List Row) (i j : Row → Names) :
    (forkLine rule w b c e xs ys i j r).length ≤ xs.length * ys.length := by
  rw [fork_single b r w nd]
  simp only [forkAt]
  split
  · apply visit_length
    intro x u d
    have h := visit_length b e ys (fun y => selectTerm (i x) (j y) r)
      (fun y => select_length (i x) (j y) r) u d
    rwa [Nat.mul_one] at h
  · exact Nat.zero_le _

end
end HasseJump.CountProgram.Guarded
