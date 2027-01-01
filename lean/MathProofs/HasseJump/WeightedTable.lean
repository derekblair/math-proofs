import MathProofs.HasseJump.WeightedRows

/-! # Retaining only the largest score at each report and bank -/

namespace HasseJump.Clique.Verifier.Weighted
open Term Finset

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype K]

-- Use the sparse engine's equality procedure for the four nested layers.
scoped instance storeEq : DecidableEq (Sparse.Store (Ports K)) :=
  Sparse.engine.eq (Ports K)

def prune (s : Finset (Row V K)) :=
  s.filter fun x : Row V K => ∀ y ∈ s, y.1 = x.1 → y.2 ≤ x.2

theorem prune_unique (s : Finset (Row V K)) : Set.InjOn Prod.fst (prune s : Set (Row V K)) := by
  intro x hx y hy h
  obtain ⟨mx,ax⟩ := mem_filter.mp hx
  obtain ⟨my,ay⟩ := mem_filter.mp hy
  exact Prod.ext h (le_antisymm (ay x mx h) (ax y my h.symm))

theorem prune_best {s : Finset (Row V K)} {z : Row V K} (hz : z ∈ s) :
    ∃ u ∈ prune s, u.1 = z.1 ∧ z.2 ≤ u.2 := by
  let a := s.filter fun x : Row V K => x.1 = z.1
  have h : z ∈ a := mem_filter.mpr ⟨hz,rfl⟩
  obtain ⟨u,hu,best⟩ := exists_max_image a Prod.snd ⟨z,h⟩
  obtain ⟨m,e⟩ := mem_filter.mp hu
  exact ⟨u,mem_filter.mpr ⟨m,fun y my ey => best y (mem_filter.mpr ⟨my,ey.trans e⟩)⟩,
    e,best z h⟩

def candidates (xs : List V) (w : V × V → ℕ) (l r : Term V K)
    (a b : Finset (Row V K)) : Finset (Row V K) :=
  ((a ×ˢ b) ×ˢ (univ : Finset (Panel K × Panel K))).image fun x =>
    joinRow xs w l r x.1.1 x.1.2 x.2.1 x.2.2

def table (xs : List V) (w : V × V → ℕ) : Term V K → Finset (Row V K)
  | .empty _ => {start V K}
  | .leaf v i => (univ : Finset (Bool × Bool)).image fun x => single xs v i x.1 x.2
  | .paint i j t => prune ((table xs w t).image (paintRow xs i j t))
  | .link i j t => prune ((table xs w t).image (linkRow xs i j t))
  | .fork l r => prune (candidates xs w l r (table xs w l) (table xs w r))

variable {xs : List V} {w : V × V → ℕ} {t : Term V K} {z : Row V K}

theorem table_unique (xs : List V) (w : V × V → ℕ) (t : Term V K) :
    Set.InjOn Prod.fst (table xs w t : Set (Row V K)) := by
  cases t with
  | empty i =>
    intro x hx y hy _
    exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
  | leaf v i =>
    intro x hx y hy e
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact Prod.ext e rfl
  | paint _ _ _ | link _ _ _ | fork _ _ => exact prune_unique _

theorem table_sound (hz : z ∈ table xs w t) :
    ∃ (X : Type) (f : X → V) (s : Script K X), Draw xs w t X f s z := by
  induction t generalizing z with
  | empty i =>
    rw [table,mem_singleton] at hz
    subst z
    exact ⟨_,_,_,.empty i⟩
  | leaf v i =>
    rw [table] at hz
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hz
    exact ⟨_,_,_,.leaf v i a b⟩
  | paint i j t ih =>
    rw [table] at hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hz).1
    obtain ⟨X,f,s,h⟩ := ih hx
    exact ⟨X,f,_,.paint i j h⟩
  | link i j t ih =>
    rw [table] at hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hz).1
    obtain ⟨X,f,s,h⟩ := ih hx
    exact ⟨X,f,_,.link i j h⟩
  | fork l r il ir =>
    rw [table] at hz
    have hc := (mem_filter.mp hz).1
    rw [candidates] at hc
    obtain ⟨⟨⟨a,b⟩,p,q⟩,m,rfl⟩ := mem_image.mp hc
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp m).1
    obtain ⟨X,f,s,dl⟩ := il ha
    obtain ⟨Y,g,u,dr⟩ := ir hb
    exact ⟨_,_,_,.fork p q dl dr⟩

end HasseJump.Clique.Verifier.Weighted
