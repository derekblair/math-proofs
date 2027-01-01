import MathProofs.HasseJump.ExpressionCoreGridBase

/-! # The grid with a corner path has distinct rows

The first part uses only undirected adjacency. On parallel lines, two
different rows with the same neighbours would have to be adjacent
endpoints of a line of length at least three. An added path vertex
has at most one grid neighbour, and the predecessors distinguish the
path vertices. The same graph also gives connectivity and degree bounds
for any numbering.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open HasseTreedepth Param Finset
open Frontier.Exact.Blocks (label label_edge)
open Profiles (target quotient project)

variable {m n : ℕ}

private theorem shift (hm : 3 ≤ m) (i : Fin m) :
    ∃ j : Fin m, i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  by_cases h : i.val = 0
  · exact ⟨⟨1,by omega⟩,.inl (by simp [h])⟩
  · exact ⟨⟨i.val-1,by omega⟩,.inr (by simp only; omega)⟩

private theorem end_of_line (hm : 3 ≤ m) {a b : Fin m × Fin m}
    (diff : a.1 ≠ b.1) (move : ∀ z, Adj a z → Adj b z) :
    (a.2.val = 0 ∨ a.2.val+1 = m) ∧
    (a.2.val+1 = b.2.val ∨ b.2.val+1 = a.2.val) := by
  have fixed (i : Fin m) (hi : a.2.val+1 = i.val ∨ i.val+1 = a.2.val) : b.2 = i :=
    ((move (a.1,i) (.inl ⟨rfl,hi⟩)).resolve_left (fun h => diff h.1.symm)).1
  obtain ⟨j,hj⟩ := shift hm a.2
  refine ⟨?_,by rw [fixed j hj]; exact hj⟩
  by_contra! h
  have l := fixed ⟨a.2.val-1,by omega⟩ (.inr (by simp only; omega))
  have r := fixed ⟨a.2.val+1,by omega⟩ (.inl rfl)
  have eq := congrArg Fin.val (l.symm.trans r)
  simp only at eq
  omega

private theorem grid_rows (hm : 3 ≤ m) (a b : Fin m × Fin m)
    (h : ∀ z, Adj a z ↔ Adj b z) : a = b := by
  have e : a.1 = b.1 := by
    by_contra diff
    have u := end_of_line hm diff (fun z => (h z).mp)
    have v := end_of_line hm (Ne.symm diff) (fun z => (h z).mpr)
    omega
  obtain ⟨i,hi⟩ := shift hm a.1
  have t := (h (i,a.2)).mp (.inr ⟨rfl,hi⟩)
  have ne : b.1 ≠ i := by omega
  exact Prod.ext e ((t.resolve_left (fun z => ne z.1)).1.symm)

private theorem mixed_rows (hm : 3 ≤ m) (a : Fin m × Fin m) (i : Fin n)
    (h : ∀ z, Tail (.inl a) z ↔ Tail (.inr i) z) : False := by
  obtain ⟨j,hj⟩ := shift hm a.1
  obtain ⟨k,hk⟩ := shift hm a.2
  have t := (h (.inl (j,a.2))).mp (.inr ⟨rfl,hj⟩)
  have u := (h (.inl (a.1,k))).mp (.inl ⟨rfl,hk⟩)
  simp only [Tail] at t u
  omega

private theorem path_rows (hm : 3 ≤ m) {i j : Fin n} (lt : i.val < j.val)
    (h : ∀ z : (Fin m × Fin m) ⊕ Fin n, Tail (.inr i) z → Tail (.inr j) z) : False := by
  by_cases zero : i.val = 0
  · let a : Fin m := ⟨0,by omega⟩
    have t := h (.inl (a,a)) ⟨rfl,rfl,zero⟩
    exact (Nat.ne_of_gt (by omega : 0 < j.val)) t.2.2
  · let k : Fin n := ⟨i.val-1,by omega⟩
    have t := h (.inr k) (.inr (by dsimp [k]; omega))
    simp only [Tail,k] at t
    omega

private theorem unique_row (hm : 3 ≤ m) (x y : (Fin m × Fin m) ⊕ Fin n)
    (h : ∀ z, Tail x z ↔ Tail y z) : x = y := by
  rcases x with a|i <;> rcases y with b|j
  · exact congrArg Sum.inl (grid_rows hm a b (fun z => h (.inl z)))
  · exact (mixed_rows hm a j h).elim
  · exact (mixed_rows hm b i (fun z => (h z).symm)).elim
  · rcases lt_trichotomy i.val j.val with l|e|r
    · exact (path_rows hm l (fun z => (h z).mp)).elim
    · exact congrArg Sum.inr (Fin.ext e)
    · exact (path_rows hm r (fun z => (h z).mpr)).elim

private theorem same_line {k : ℕ} (u : Fin k → ℕ)
    (step : ∀ i j : Fin k, i.val+1 = j.val → u i = u j)
    (z : Fin k) (zero : z.val = 0) (x : Fin k) : u x = u z := by
  rcases x with ⟨i,hi⟩
  induction i with
  | zero => exact congrArg u (Fin.ext zero.symm)
  | succ i ih => exact (step ⟨i,by omega⟩ ⟨i+1,hi⟩ rfl).symm.trans (ih (by omega))

/-- Four directions suffice even at the attachment, where the path
uses the negative first-coordinate direction. -/
private def direction : (Fin m × Fin m) ⊕ Fin n → (Fin m × Fin m) ⊕ Fin n → Fin 4
  | .inl x,.inl y =>
    if x.1 = y.1 then (if x.2.val+1 = y.2.val then 0 else 1)
    else if x.1.val+1 = y.1.val then 2 else 3
  | .inl _,.inr _ => 3
  | .inr _,.inl _ => 1
  | .inr i,.inr j => if i.val+1 = j.val then 0 else 1

private theorem same_direction {x y z : (Fin m × Fin m) ⊕ Fin n}
    (a : Tail x y) (b : Tail x z) (e : direction x y = direction x z) : y = z := by
  cases x <;> cases y <;> cases z <;>
    simp only [Tail,Adj,direction,Sum.inl.injEq,Sum.inr.injEq,
      Prod.ext_iff,Fin.ext_iff,reduceCtorEq] at * <;>
    (try split_ifs at e) <;> omega

variable {p : Poset} (f : ((Fin m × Fin m) ⊕ Fin n) ≃ Fin p.code.N)
  (adj : ∀ x y, target false p (f x) (f y) ↔ Tail x y)
include adj

theorem distinct_profiles (hm : 3 ≤ m) : (quotient p).code.N = p.code.N := by
  have inj : Function.Injective (project p) := by
    intro x y eq
    obtain ⟨a,rfl⟩ := f.surjective x
    obtain ⟨b,rfl⟩ := f.surjective y
    refine congrArg f (unique_row hm a b (fun z => ?_))
    rw [← adj,← adj,← Profiles.target_eq false p,← Profiles.target_eq false p (f b),eq]
  exact (Profiles.size_le p).antisymm (by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj)

theorem connected_of_tail (hm : 3 ≤ m) : Connected p := by
  let u := fun x => label p (f x).val
  let o : Fin m := ⟨0,by omega⟩
  have link (x y) (e : Tail x y) : u x = u y := label_edge p ((adj x y).mpr e)
  have root (x) : u x = u (.inl (o,o)) := by
    rcases x with ⟨a,b⟩|i
    · refine (same_line (fun j => u (.inl (j,b))) ?_ o rfl a).trans
        (same_line (fun j => u (.inl (o,j))) ?_ o rfl b)
      · exact fun j k h => link _ _ (.inr ⟨rfl,.inl h⟩)
      · exact fun j k h => link _ _ (.inl ⟨rfl,.inl h⟩)
    · let z : Fin n := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
      exact (same_line (fun j => u (.inr j)) (fun j k h => link _ _ (.inl h))
        z rfl i).trans (link _ _ ⟨rfl,rfl,rfl⟩)
  intro x y
  obtain ⟨a,rfl⟩ := f.surjective x
  obtain ⟨b,rfl⟩ := f.surjective y
  exact (root a).trans (root b).symm

theorem degree_of_tail : Degree p 4 := by
  intro x
  obtain ⟨a,rfl⟩ := f.surjective x
  let U := neighbors (target false p) (f a)
  have edge (y : ↥U) : Tail a (f.symm y.val) := by
    apply (adj _ _).mp
    rw [Equiv.apply_symm_apply]
    exact (mem_filter.mp y.property).2
  have inj : Function.Injective (fun y : ↥U => direction a (f.symm y.val)) :=
    fun y z eq => Subtype.ext (f.symm.injective (same_direction (edge y) (edge z) eq))
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective _ inj

end HasseJump.Clique.Search.Cores.Traces.Grid
