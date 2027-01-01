import MathProofs.HasseJump.BagCompletion

/-! # Every tentative insertion costs at most one unit of width

Move one endpoint above every vertex. This is only a bound for the
oracle inputs. The construction of the report never sees this order.
-/

namespace HasseJump.Frontier.Exact.Completion
open Finset

variable {V : Type} [Fintype V] {G : V → V → Prop} {k : ℕ}

theorem trial (width : TreewidthLE G k) (p : V × V) :
    TreewidthLE (joinPair G p) (k+1) := by
  classical
  obtain ⟨D⟩ := width
  obtain ⟨r,h⟩ := Frontier.complete G k D
  let a := p.1
  let t := fun x y => decide (y = a ∨ (x ≠ a ∧ r x y = true))
  have read (x y) : t x y ↔ y = a ∨ (x ≠ a ∧ r x y = true) := decide_eq_true_iff
  have old {x y} (xy : r x y) (hx : x ≠ a) : t x y :=
    (read _ _).mpr (.inr ⟨hx,xy⟩)
  have back {x y} (xy : t x y) (hy : y ≠ a) : x ≠ a ∧ r x y = true :=
    ((read _ _).mp xy).resolve_left hy
  suffices good : Frontier.Valid (joinPair G p) t (k+1) by
    obtain ⟨T,_⟩ := Frontier.sound _ _ _ good
    exact ⟨T⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x
    by_cases eq : x = a
    · exact (read _ _).mpr (.inl eq)
    exact old (h.1 x) eq
  · intro x y z xy yz
    by_cases eq : z = a
    · exact (read _ _).mpr (.inl eq)
    obtain ⟨ny,v⟩ := back yz eq
    obtain ⟨nx,u⟩ := back xy ny
    exact old (h.2.1 _ _ _ u v) nx
  · intro x y xy yx
    by_cases ny : y = a
    · exact (((read _ _).mp yx).resolve_right (fun m => m.1 ny)).trans ny.symm
    obtain ⟨nx,u⟩ := back xy ny
    exact h.2.2.1 _ _ u (back yx nx).2
  · intro x y z xy xz
    by_cases ny : y = a
    · exact .inr ((read _ _).mpr (.inl ny))
    by_cases nz : z = a
    · exact .inl ((read _ _).mpr (.inl nz))
    exact (h.2.2.2.1 _ _ _ (back xy ny).2 (back xz nz).2).imp
      (fun e => old e ny) (fun e => old e nz)
  · intro x y edge
    by_cases nx : x = a
    · exact .inr ((read _ _).mpr (.inl nx))
    by_cases ny : y = a
    · exact .inl ((read _ _).mpr (.inl ny))
    have u : G x y := Or.resolve_right edge (fun e => e.elim (fun q => nx q.1) (fun q => ny q.2))
    exact (h.2.2.2.2.1 _ _ u).imp (fun e => old e nx) (fun e => old e ny)
  · intro x
    have sub : bag (joinPair G p) t x ⊆ insert a (bag G r x) := by
      intro y m
      by_cases ny : y = a
      · exact mem_insert.mpr (.inl ny)
      obtain ⟨xy,info⟩ := (Frontier.mem _ _ _ _).mp m
      obtain ⟨nx,u⟩ := back xy ny
      refine mem_insert_of_mem ((Frontier.mem _ _ _ _).mpr ⟨u,?_⟩)
      rcases info with eq | ⟨z,zx,e⟩
      · exact .inl eq
      obtain ⟨nz,v⟩ := back zx nx
      refine .inr ⟨z,v,?_⟩
      rcases e with (e | b | c) | (e | b | c)
      · exact .inl e
      · exact (nz b.1).elim
      · exact (ny c.2).elim
      · exact .inr e
      · exact (ny b.1).elim
      · exact (nz c.2).elim
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.succ_le_succ (h.2.2.2.2.2 x)))

def Reliable (ask : (V → V → Prop) → Bool) (k : ℕ) :=
  ∀ H, TreewidthLE H (k+1) → (ask H = true ↔ TreewidthLE H k)

theorem limited {ask : (V → V → Prop) → Bool} (ok : Reliable ask k)
    (width : TreewidthLE G k) (ps : List (V × V))
    (all : ∀ x y, G x y ∨ (x,y) ∈ ps ∨ (y,x) ∈ ps) :
    let H := fill ask G ps
    Inside G H ∧ TreewidthLE H k ∧ Sealed H k := by
  classical
  let ref := fun H : V → V → Prop => decide (TreewidthLE H k)
  have correct : Decides ref k := fun _ => decide_eq_true_iff
  have same (qs : List (V × V)) (J : V → V → Prop) (fit : TreewidthLE J k) :
      fill ask J qs = fill ref J qs := by
    induction qs generalizing J with
    | nil => rfl
    | cons p qs ih =>
      have eq := Bool.eq_iff_iff.mpr ((ok _ (trial fit p)).trans (correct _).symm)
      rw [fill,fill,eq]
      apply ih
      split
      · exact (correct _).mp (by assumption)
      · exact fit
  have spec := fill_spec correct width ps all
  rw [same ps G width]
  exact spec

end HasseJump.Frontier.Exact.Completion
