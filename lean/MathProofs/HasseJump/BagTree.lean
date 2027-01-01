import MathProofs.HasseJump.ScheduleRegions

/-! # Binary trees of bags and their highest occurrences

A position is a path from the root, with false for the left child.
An invalid position has an empty bag. Equal bags at different positions
remain different nodes, including when both bags are empty.
-/

namespace HasseJump.Frontier

inductive BagTree (V : Type)
  | tip (bag : List V)
  | fork (bag : List V) (left right : BagTree V)

variable {V : Type}

def Schedule.bags : Schedule V → BagTree V
  | .tip b => .tip b
  | .fork b _ l r => .fork b (Schedule.bags l) (Schedule.bags r)

namespace BagTree
open Finset

abbrev Path := List Bool

def look : BagTree V → Path → List V
  | .tip b, [] => b
  | .tip _, _ :: _ => []
  | .fork b _ _, [] => b
  | .fork _ l _, false :: p => look l p
  | .fork _ _ r, true :: p => look r p

theorem look_root (s : Schedule V) : s.bags.look [] = s.root := by
  cases s <;> rfl

def paths : BagTree V → Finset Path
  | .tip _ => {[]}
  | .fork _ l r =>
    insert [] ((paths l).image (List.cons false) ∪ (paths r).image (List.cons true))

theorem path_of_mem {T : BagTree V} {x : V} {p : Path} (h : x ∈ T.look p) : p ∈ T.paths := by
  induction T generalizing p with
  | tip b =>
    cases p with
    | nil => exact mem_singleton_self _
    | cons => exact False.elim (List.not_mem_nil h)
  | fork b l r il ir =>
    cases p with
    | nil => exact mem_insert_self _ _
    | cons bit p =>
      rw [paths]
      apply mem_insert_of_mem
      cases bit
      · exact mem_union_left _ (mem_image_of_mem (List.cons false) (il h))
      · exact mem_union_right _ (mem_image_of_mem (List.cons true) (ir h))

/-- All occurrences descend from this one, and there is no gap. -/
structure Home (T : BagTree V) (x : V) (p : Path) : Prop where
  here : x ∈ T.look p
  above : ∀ q, x ∈ T.look q → p <+: q
  between : ∀ q, x ∈ T.look q → ∀ r, p <+: r → r <+: q → x ∈ T.look r

variable {b : List V} {l r : BagTree V} {x : V} {p : Path}

private theorem under_nil {q : Path} (h : q <+: []) : q = [] :=
  h.eq_of_length (Nat.eq_zero_of_le_zero h.length_le)

private theorem descend {a : Bool} {u v : Path} (h : u <+: v) :
    a :: u <+: a :: v := by
  obtain ⟨tail,eq⟩ := h
  exact ⟨tail,congrArg (List.cons a) eq⟩

private theorem strip {a c : Bool} {u v : Path} (h : a :: u <+: c :: v) :
    a = c ∧ u <+: v := by
  obtain ⟨tail,eq⟩ := h
  have e : a :: (u ++ tail) = c :: v := eq
  exact ⟨(List.cons.inj e).1,tail,(List.cons.inj e).2⟩

theorem Home.root {T : BagTree V} (h : Home T x p) (mem : x ∈ T.look []) :
    Home T x [] := by
  have eq := under_nil (h.above [] mem)
  exact eq ▸ h

theorem home_tip (mem : x ∈ b) : Home (.tip b) x [] := by
  refine ⟨mem,fun q _ => ⟨q,rfl⟩,?_⟩
  rintro (_ | ⟨a,q⟩) h u _ hu
  · rw [under_nil hu]
    exact mem
  · exact False.elim (List.not_mem_nil h)

/-- A vertex at the new root must reach every child in which it occurs. -/
theorem home_join (mem : x ∈ b)
    (left : ∀ q, x ∈ l.look q → Home l x [])
    (right : ∀ q, x ∈ r.look q → Home r x []) :
    Home (.fork b l r) x [] := by
  refine ⟨mem,fun q _ => ⟨q,rfl⟩,?_⟩
  intro q h u _ hu
  cases u with
  | nil => exact mem
  | cons a u =>
    cases q with
    | nil => exact absurd (under_nil hu) (by simp)
    | cons c q =>
      obtain ⟨e,sub⟩ := strip hu
      subst c
      cases a
      · exact (left q h).between q h u ⟨u,rfl⟩ sub
      · exact (right q h).between q h u ⟨u,rfl⟩ sub

/-- Off the new root all occurrences are in a single child. -/
theorem home_child {T C : BagTree V} {a : Bool} (h : Home C x p)
    (atChild : ∀ q, T.look (a :: q) = C.look q)
    (onlyChild : ∀ q, x ∈ T.look q → ∃ v, q = a :: v) :
    Home T x (a :: p) := by
  refine ⟨by rw [atChild]; exact h.here,?_,?_⟩
  · intro q hq
    obtain ⟨v,rfl⟩ := onlyChild q hq
    rw [atChild] at hq
    exact descend (h.above v hq)
  · intro q hq u pu uq
    obtain ⟨v,rfl⟩ := onlyChild q hq
    cases u with
    | nil => exact absurd (under_nil pu) (by simp)
    | cons c u =>
      obtain ⟨e,sub⟩ := strip pu
      subst c
      rw [atChild] at hq ⊢
      exact h.between v hq u sub (strip uq).2

end BagTree
end HasseJump.Frontier
