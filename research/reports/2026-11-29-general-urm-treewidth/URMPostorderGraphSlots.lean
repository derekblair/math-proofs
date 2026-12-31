import Init

/-!
Top-down numbering of a junction. All inherited names retain their
slots. Fill the remaining names with the least free indices. Only
values on the current bag are meaningful, so a slot may be reused
in a descendant once its earlier name leaves the bag.
-/
namespace URMSeparator.Slots

abbrev Map (t : Nat) := Nat → Fin (t+1)
abbrev Region := Nat → Prop
def mem (s : List Nat) : Region := fun x => x ∈ s

variable {t : Nat} {r : Map t} {j out : List Nat}

def Injects (r : Map t) (a : Region) : Prop :=
  ∀ x, a x → ∀ y, a y → r x = r y → x = y

def fresh (used : List (Fin (t+1))) :=
  ((List.finRange (t+1)).find? fun i => decide (i ∉ used)).getD 0

theorem fresh_ok {used : List (Fin (t+1))} (room : used.length < t+1) :
    fresh used ∉ used := by
  unfold fresh
  cases e : (List.finRange (t+1)).find? (fun i => decide (i ∉ used)) with
  | some i =>
    have ok := List.find?_some e
    exact of_decide_eq_true ok
  | none =>
    have all := List.find?_eq_none.mp e
    have sub : List.finRange (t+1) ⊆ used := by
      intro i mi
      by_cases h : i ∈ used
      · exact h
      exact False.elim (all i mi (decide_eq_true h))
    have le := (List.nodup_finRange _).length_le_of_subset sub
    rw [List.length_finRange] at le
    omega

def install (r : Map t) (seen : List Nat) (x : Nat) : Map t :=
  let i := fresh (seen.map r)
  fun y => if y = x then i else r y

private theorem insert {seen : List Nat} {x : Nat} (ok : Injects r (mem seen))
    (room : seen.length < t+1) : Injects (install r seen x) (mem (x::seen)) := by
  have miss : ∀ y ∈ seen, fresh (seen.map r) ≠ r y := by
    intro y hy eq
    exact fresh_ok (used := seen.map r) (by simpa using room)
      (List.mem_map.mpr ⟨y,hy,eq.symm⟩)
  intro a ha b hb eq
  simp only [install] at eq
  simp only [mem,List.mem_cons] at ha hb
  split at eq <;> split at eq
  · exact Eq.trans ‹a = x› (Eq.symm ‹b = x›)
  · exact False.elim (miss b (hb.resolve_left ‹_›) eq)
  · exact False.elim (miss a (ha.resolve_left ‹_›) eq.symm)
  · exact ok _ (ha.resolve_left ‹_›) _ (hb.resolve_left ‹_›) eq

def fill : List Nat → List Nat → Map t → Map t
  | [], _, r => r
  | x::xs, seen, r =>
    if x ∈ seen then fill xs seen r
    else fill xs (x::seen) (install r seen x)

private theorem filled {todo seen : List Nat} (room : j.length ≤ t+1)
    (sub : todo ⊆ j) (covered : ∀ x ∈ j, x ∈ seen ∨ x ∈ todo)
    (incl : seen ⊆ j) (distinct : seen.Nodup) (ok : Injects r (mem seen)) :
    Injects (fill todo seen r) (mem j) ∧ ∀ x ∈ seen, fill todo seen r x = r x := by
  induction todo generalizing seen r with
  | nil =>
    have all : j ⊆ seen := fun x hx => (covered x hx).resolve_right (by simp)
    exact ⟨fun x hx y hy => ok x (all hx) y (all hy),fun _ _ => rfl⟩
  | cons x xs ih =>
    have tail : xs ⊆ j := fun _ h => sub (List.mem_cons_of_mem _ h)
    rw [fill]
    split
    · rename_i m
      apply ih tail _ incl distinct ok
      intro y hy
      rcases covered y hy with a|a
      · exact .inl a
      rcases List.mem_cons.mp a with rfl|b
      · exact .inl m
      exact .inr b
    · rename_i miss
      have sub' : x::seen ⊆ j := List.cons_subset.mpr ⟨sub List.mem_cons_self,incl⟩
      have distinct' := List.nodup_cons.mpr ⟨miss,distinct⟩
      have short := Nat.le_trans (distinct'.length_le_of_subset sub') room
      have cov : ∀ y ∈ j, y ∈ x::seen ∨ y ∈ xs := by
        intro y hy
        have := covered y hy
        simp only [List.mem_cons] at this ⊢
        exact this.elim (fun h => .inl (.inr h))
          (fun h => h.elim (fun e => .inl (.inl e)) Or.inr)
      obtain ⟨inj,keep⟩ := ih tail cov sub' distinct' (insert ok short)
      refine ⟨inj,fun y hy => ?_⟩
      rw [keep _ (List.mem_cons_of_mem _ hy)]
      have ne : y ≠ x := fun e => miss (e ▸ hy)
      simp [install,ne]

def assign (j out : List Nat) (r : Map t) :=
  fill j (j.filter fun x => decide (x ∈ out)) r

theorem assign_ok (distinct : j.Nodup) (room : j.length ≤ t+1)
    (ok : Injects r (fun x => x ∈ j ∧ x ∈ out)) :
    Injects (assign j out r) (mem j) ∧ ∀ x ∈ j, x ∈ out → assign j out r x = r x := by
  let kept := j.filter fun x => decide (x ∈ out)
  have hit (x : Nat) : x ∈ kept ↔ x ∈ j ∧ x ∈ out := by simp [kept]
  have valid : Injects r (mem kept) := fun x hx y hy => ok x ((hit x).mp hx) y ((hit y).mp hy)
  obtain ⟨inj,same⟩ := filled (todo := j) room (fun _ h => h)
    (fun _ h => .inr h) (fun _ h => (List.mem_filter.mp h).1) (distinct.filter _) valid
  exact ⟨inj,fun x h k => same x ((hit x).mpr ⟨h,k⟩)⟩

end URMSeparator.Slots

#print axioms URMSeparator.Slots.fresh_ok
#print axioms URMSeparator.Slots.assign_ok
