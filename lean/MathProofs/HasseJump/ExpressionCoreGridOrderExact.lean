import MathProofs.HasseJump.ExpressionCoreGridOrder

/-! # Attaining both bounds on the order

A three-by-three subgrid already witnesses degree at least four
and height at least two. No assumption on other edges is needed.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open HasseTreedepth Param Finset
open Profiles (target quotient)

private theorem edge_height {p : Poset} {x y : Fin p.code.N}
    (e : target false p x y) : 2 ≤ p.code.height := by
  have cap : HeightLE p.code.rel p.code.height :=
    csInf_mem (s := {k | HeightLE p.code.rel k})
      ⟨p.code.N,fun s _ => (card_le_univ s).trans_eq (Fintype.card_fin _)⟩
  have pair : p.code.rel x y ∨ p.code.rel y x := e.imp And.left And.left
  have ne : x ≠ y := by
    rintro rfl
    exact p.isPoset.irrefl _ (pair.elim id id)
  have size : ({x,y} : Finset _).card = 2 := by simp [ne]
  rw [← size]
  refine cap _ (fun a ha b hb diff => ?_)
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    first | exact (diff rfl).elim | exact pair | exact pair.symm

theorem attained {m : ℕ} {p : Poset} (f : Fin m × Fin m → Fin p.code.N)
    (inj : Function.Injective f) (adj : ∀ x y, Adj x y → target false p (f x) (f y))
    (hm : 3 ≤ m) :
    2 ≤ p.code.height ∧ ∃ x, 4 ≤ (neighbors (target false p) x).card := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  let c : Fin m := ⟨2,by omega⟩
  let L : Finset (Fin m × Fin m) := {(a,b),(c,b),(b,a),(b,c)}
  have size : L.card = 4 := by simp [L,a,b,c,Fin.ext_iff]
  have into : L.image f ⊆ neighbors (target false p) (f (b,b)) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_univ _,adj _ _ ?_⟩
    simp only [L,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> simp [Adj,a,b,c]
  refine ⟨edge_height (adj (a,b) (b,b) (.inr ⟨rfl,.inl rfl⟩)),f (b,b),?_⟩
  rw [← size,← card_image_of_injective _ inj]
  exact card_le_card into

/-- Exact size, height and maximum degree for every path length. -/
theorem full_family (m n : ℕ) (hm : 3 ≤ m) :
    ∃ (p : Poset) (f : ((Fin m × Fin m) ⊕ Fin n) ≃ Fin p.code.N),
      (∀ x y, target false p (f x) (f y) ↔ Tail x y) ∧ Connected p ∧
      (quotient p).code.N = p.code.N ∧ p.code.height = 2 ∧ Degree p 4 ∧
      (∃ x, (neighbors (target false p) x).card = 4) ∧ p.code.N = m*m+n := by
  obtain ⟨p,f,adj,con,sz,short,deg,len⟩ := family m n hm
  obtain ⟨lower,x,big⟩ := attained (p := p) (fun x => f (.inl x))
    (fun _ _ e => Sum.inl.inj (f.injective e)) (fun x y => (adj (.inl x) (.inl y)).mpr) hm
  exact ⟨p,f,adj,con,sz,short.antisymm lower,deg,⟨x,(deg x).antisymm big⟩,len⟩

end HasseJump.Clique.Search.Cores.Traces.Grid
