import MathProofs.HasseJump.Treewidth

/-! # Closed integer intervals with reusable labels

A label is unique at each time. The same data will give both a path
decomposition and a linear expression. Times need not be consecutive.
-/

namespace HasseJump
open Finset HasseTreedepth

structure Intervals (V K : Type) where
  lo : V → ℕ
  hi : V → ℕ
  key : V → K
  nonempty : ∀ x, lo x ≤ hi x
  separate : ∀ x y, lo x ≤ hi y → lo y ≤ hi x → key x = key y → x = y

namespace Intervals

variable {V K : Type} (A : Intervals V K)

def Meets (x y : V) := A.lo x ≤ A.hi y ∧ A.lo y ≤ A.hi x

def Supports (G : V → V → Prop) := ∀ x y, G x y → A.Meets x y

theorem meet_self (x : V) : A.Meets x x := ⟨A.nonempty x,A.nonempty x⟩

theorem swap {x y : V} (h : A.Meets x y) : A.Meets y x := h.symm

variable [Fintype V]

def bagAt (i : ℕ) : Finset V := univ.filter fun x => A.lo x ≤ i ∧ i ≤ A.hi x

theorem bagAt_card [Fintype K] (i : ℕ) : (A.bagAt i).card ≤ Fintype.card K := by
  classical
  have mem (x : V) : x ∈ A.bagAt i ↔ A.lo x ≤ i ∧ i ≤ A.hi x := by simp [bagAt]
  have inj : Set.InjOn A.key (↑(A.bagAt i) : Set V) := by
    intro x hx y hy
    obtain ⟨a,b⟩ := (mem x).mp hx
    obtain ⟨c,d⟩ := (mem y).mp hy
    exact A.separate x y (a.trans d) (c.trans b)
  rw [← card_image_of_injOn inj]
  exact card_le_univ _

/-- The width can be measured directly on the bags. No later times are
needed once every vertex has started. -/
theorem path_of_bags {G : V → V → Prop} (h : A.Supports G)
    {t last : ℕ} (begun : ∀ x, A.lo x ≤ last)
    (bound : ∀ i ≤ last, (A.bagAt i).card ≤ t+1) : PathwidthLE G t := by
  let n := last + 1
  let home (x : V) : Fin n := ⟨A.lo x,Nat.lt_succ_of_le (begun x)⟩
  obtain ⟨F,anc⟩ := forest_of_order (G := fun _ _ : Fin n => False) (d := n)
    (fun x y => y ≤ x) (fun _ => le_rfl) (fun a b => b.trans a)
    (fun a b => le_antisymm b a) (fun _ _ => le_total _ _)
    (fun _ _ hf => hf.elim)
    (fun _ s _ => (card_le_univ s).trans_eq (Fintype.card_fin _))
  let bag (i : Fin n) := A.bagAt i.val
  have mem (x : V) (i : Fin n) : x ∈ bag i ↔ A.lo x ≤ i.val ∧ i.val ≤ A.hi x := by
    simp [bag,bagAt]
  have atHome (x) : x ∈ bag (home x) := (mem x _).mpr ⟨le_rfl,A.nonempty x⟩
  have small (i : Fin n) : (bag i).card ≤ t + 1 := bound i.val (Nat.le_of_lt_succ i.isLt)
  refine ⟨⟨Fin n,inferInstance,n,F,bag,small,home,atHome,?_,?_,?_⟩,?_⟩
  · intro i x hx
    exact (anc i (home x)).mpr ((mem _ _).mp hx).1
  · intro i j x hx hij hj
    exact (mem _ _).mpr ⟨(anc j (home x)).mp hj,
      Nat.le_trans ((anc i j).mp hij) ((mem _ _).mp hx).2⟩
  · intro x y e
    rcases le_total (A.lo x) (A.lo y) with a | a
    · exact ⟨home y,(mem x _).mpr ⟨a,(h x y e).2⟩,atHome y⟩
    · exact ⟨home x,atHome x,(mem y _).mpr ⟨a,(h x y e).1⟩⟩
  · intro i j
    exact (le_total j i).imp (anc i j).mpr (anc j i).mpr

variable [Fintype K]

/-- Use all times up to the last start, including time zero on empty input. -/
theorem path {G : V → V → Prop} (h : A.Supports G)
    {t : ℕ} (size : Fintype.card K ≤ t+1) : PathwidthLE G t :=
  A.path_of_bags h (last := univ.sup A.lo) (fun x => le_sup (f := A.lo) (mem_univ x))
    (fun i _ => (A.bagAt_card i).trans size)

end Intervals
end HasseJump
