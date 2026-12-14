import MathProofs.ProjectiveNine.Routes
namespace ProjectiveNine
open Finset
variable {V : Type} [DecidableEq V] {R : V → V → Prop} {A S : Finset V}
  {a b x y w : V}

/-- At an internal vertex of a simple path on a polygon, both polygon
edges are used. The path can go around the far side of a triangle on
either edge, inserting its third vertex exactly once. -/
theorem RingOn.detour (p : RingOn R A) (t : Trace R a b S) (d : a ≠ b)
    (as₁ : a ∉ S) (bs : b ∉ S) (aa : a ∈ A) (ba : b ∈ A) (sub : S ⊆ A)
    (hx : x ∈ S) (hy : y ∈ A) (e : R x y)
    (nw : w ∉ A) (u : R x w) (v : R w y) : Trace R a b (insert w S) := by
  have wn (z : V) (h : z ∈ A) : z ≠ w := by rintro rfl; exact nw h
  induction t with
  | edge => simp at hx
  | @step i j k L ij t jl ih =>
    have ja := sub (mem_insert_self _ _)
    have sl : L ⊆ A := (subset_insert _ _).trans sub
    have wl : w ∉ L := fun r => nw (sl r)
    simp only [mem_insert,not_or] at as₁ bs
    rcases mem_insert.mp hx with rfl|xt
    · obtain ⟨z,_,n,_,neighbors⟩ := p.degree ja aa (p.sym ij)
      rcases neighbors y hy e with rfl|rfl
      · exact Trace.step (p.sym v) (Trace.step (p.sym u) t jl)
          (by simp [Ne.symm (wn _ ja),wl])
      · rw [insert_comm w]
        apply Trace.step ij _ (by simp [wn _ ja,jl])
        cases t with
        | edge jk =>
          obtain rfl := (neighbors k ba jk).resolve_left d.symm
          exact Trace.step u (Trace.edge v) (notMem_empty _)
        | @step _ r _ L' jr tail fresh =>
          obtain rfl := (neighbors r (sl (mem_insert_self _ _)) jr).resolve_left
            (fun e => as₁.2 (by simp [e]))
          exact Trace.step u (Trace.step v tail fresh) wl
    · rw [insert_comm w]
      exact Trace.step ij (ih (Ne.symm bs.1) jl bs.2 ja ba sl xt) (by simp [wn _ ja,jl])

/-- Close two internally disjoint arcs. -/
theorem close {B C : Finset V} (t : Trace R x y S) (r : Trace R y x B)
    (h : S ⊆ A) (k : B ⊆ C) (eq : A ∩ C = {x,y})
    (l : x ∉ S) (m : y ∉ S) (a : x ∉ B) (b : y ∉ B)
    (d : x ≠ y) (size : 3 ≤ (A ∪ C).card)
    (all : A ∪ C = insert x (insert y (S ∪ B))) : Cycle R (A ∪ C) := by
  refine ⟨size,x,_,by simp [d,l,a],all,t.join r m b ?_⟩
  apply disjoint_left.mpr
  intro z zs zb
  have e : z ∈ A ∩ C := mem_inter.mpr ⟨h zs,k zb⟩
  rw [eq] at e
  simp only [mem_insert,mem_singleton] at e
  rcases e with rfl|rfl
  · exact l zs
  · exact m zs

end ProjectiveNine
