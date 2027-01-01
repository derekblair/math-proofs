import MathProofs.HasseJump.GridBoard
import MathProofs.HasseJump.ClauseModels
import Mathlib.Data.Fintype.Option

/-! # Encoding a clique in sorted order

The last value is reserved. When enabled it can meet only itself, so a
single use forces a constant word. The other words have one canonical
ordering per clique.
-/

namespace HasseJump.Clique.Grid
open HasseTreedepth Param Finset
open WeightedCNF (Cliques support ordered_unique)

def gate (pad : Bool) (n : ℕ) (rows : List (List Bool)) (i j x y : ℕ) :=
  (pad && decide (x = n) && decide (y = n)) ||
    (decide (x < n) && decide (y < n) &&
      ((decide (i = j) && decide (x = y)) ||
        (gadjN rows x y && ((decide (i < j) && decide (x < y)) ||
          (decide (j < i) && decide (y < x))))))

variable (g : GraphCode) (k : ℕ) (pad : Bool)

def rule (i j : Fin k) (x y : Fin (g.m+1)) : Prop :=
  gate pad g.m (rowsOf g.adj) i j x y = true

theorem diagonal (i : Fin k) (x y : Fin (g.m+1)) (h : rule g k pad i i x y) : x = y := by
  simp only [rule,gate,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  apply Fin.ext
  rcases h with ⟨⟨_,a⟩,b⟩ | ⟨_,⟨_,eq⟩ | ⟨_,⟨lt,_⟩ | ⟨lt,_⟩⟩⟩
  · exact a.trans b.symm
  · exact eq
  · exact (lt_irrefl _ lt).elim
  · exact (lt_irrefl _ lt).elim

def liftValue (x : Fin g.m) : Fin (g.m+1) := ⟨x.val,Nat.lt_succ_of_lt x.isLt⟩

theorem ordinary (i j : Fin k) (x y : Fin g.m) :
    rule g k pad i j (liftValue g x) (liftValue g y) ↔
      (i = j ∧ x = y) ∨ (g.graph.Adj x y ∧ ((i < j ∧ x < y) ∨ (j < i ∧ y < x))) := by
  change gate pad g.m (rowsOf g.adj) i j x.val y.val = true ↔ _
  simp only [gate,gadjN_rowsOf,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    x.isLt,y.isLt,x.isLt.ne,and_false,false_and,false_or,true_and,Fin.val_inj,Fin.lt_def]

abbrev Sorted := {u : Fin k → Fin g.m // StrictMono u ∧
  ∀ i j, i ≠ j → g.graph.Adj (u i) (u j)}

def forget (u : Sorted g k) : Cliques g.graph k := by
  refine ⟨support u.val,(SimpleGraph.isNClique_iff _).mpr ⟨?_,?_⟩⟩
  · intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_coe.mp hy)
    exact u.property.2 i j fun e => ne (congrArg u.val e)
  · rw [support,card_image_of_injective _ u.property.1.injective,card_univ,Fintype.card_fin]

theorem forget_bijective : Function.Bijective (forget g k) := by
  constructor
  · intro u v eq
    exact Subtype.ext (ordered_unique u.property.1 v.property.1 (congrArg Subtype.val eq))
  · rintro ⟨s,h⟩
    let u := s.orderEmbOfFin h.card_eq
    have m : ∀ i, u i ∈ s := s.orderEmbOfFin_mem h.card_eq
    exact ⟨⟨u,u.strictMono,fun i j ne => h.isClique (m i) (m j)
      (fun e => ne (u.injective e))⟩,Subtype.ext (Finset.image_orderEmbOfFin_univ _ _)⟩

def word (u : Sorted g k) : Line (rule g k pad) := by
  refine ⟨fun i => liftValue g (u.val i),fun i j => (ordinary g k pad i j _ _).mpr ?_⟩
  rcases lt_trichotomy i j with lt | eq | gt
  · exact .inr ⟨u.property.2 i j lt.ne,.inl ⟨lt,u.property.1 lt⟩⟩
  · exact .inl ⟨eq,congrArg u.val eq⟩
  · exact .inr ⟨u.property.2 i j gt.ne',.inr ⟨gt,u.property.1 gt⟩⟩

theorem word_injective : Function.Injective (word g k pad) := by
  intro u v h
  exact Subtype.ext (funext fun i => Fin.ext
    (congrArg (fun a : Line (rule g k pad) => (a.val i).val) h))

end HasseJump.Clique.Grid
