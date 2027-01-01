import MathProofs.HasseJump.BagLeafLayoutHost

/-! # Composing contractions with deletions on the original names

A total map remembers even the retired names. Only names in the live
set represent vertices. At the next step we isolate the retired names
before contracting anything. This keeps their fibres connected and
prevents them from supplying edges of the next piece.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset

variable {n : ℕ} {G H K : Fin n → Fin n → Bool} {U V : Area n}
  {f g : Fin n → Fin n}

/-- A minor on named vertices retaining every edge between distinct
surviving images. The map fixes all surviving names. -/
structure Projection (G H : Fin n → Fin n → Bool) (U : Area n)
    (f : Fin n → Fin n) : Prop where
  model : MinorMap G H U f
  fixed : ∀ x ∈ U, f x = x
  edge : ∀ x y, f x ∈ U → f y ∈ U → f x ≠ f y → G x y = true → H (f x) (f y) = true

theorem Projection.start (G : Fin n → Fin n → Bool) : Projection G G univ id := by
  refine ⟨⟨?_,fun x _ y _ e => ⟨x,y,rfl,rfl,e⟩⟩,fun _ _ => rfl,fun _ _ _ _ _ e => e⟩
  intro y P start _ x mx
  obtain ⟨z,hz,pz⟩ := start
  have eq : z = x := (mem_filter.mp hz).2.trans (mem_filter.mp mx).2.symm
  exact eq ▸ pz

/-- Lift an edge of the intermediate graph in either orientation. -/
theorem Projection.lift (h : Projection G H U f) {x y : Fin n}
    (e : induced H U x y = true ∨ induced H U y x = true) :
    ∃ i j, f i = x ∧ f j = y ∧ (G i j = true ∨ G j i = true) := by
  rcases e with a | b
  · obtain ⟨mx,my,exy⟩ := induced_iff.mp a
    obtain ⟨i,j,p,q,e⟩ := h.model.2 _ mx _ my exy
    exact ⟨i,j,p,q,.inl e⟩
  obtain ⟨my,mx,eyx⟩ := induced_iff.mp b
  obtain ⟨j,i,q,p,e⟩ := h.model.2 _ my _ mx eyx
  exact ⟨i,j,p,q,.inr e⟩

theorem Projection.fibres (h : Projection G H U f)
    (con : ConnectedFibres (induced H U) g) : ConnectedFibres G (g ∘ f) := by
  intro v P start closed y my
  obtain ⟨x,mx,px⟩ := start
  have fx : g (f x) = v := (mem_filter.mp mx).2
  have fy : g (f y) = v := (mem_filter.mp my).2
  let hit := fun a => ∃ i, f i = a ∧ P i
  have spread (a : Fin n) (ma : g a = v) (p : hit a) (j : Fin n) (fj : f j = a) : P j := by
    obtain ⟨i,fi,pi⟩ := p
    have inside (z : Fin n) (h : f z = a) : z ∈ univ.filter (fun w => (g ∘ f) w = v) :=
      mem_filter.mpr ⟨mem_univ _,(congrArg g h).trans ma⟩
    refine h.model.1 a P ⟨i,mem_filter.mpr ⟨mem_univ _,fi⟩,pi⟩ ?_ j
      (mem_filter.mpr ⟨mem_univ _,fj⟩)
    exact fun u mu z mz => closed u (inside u (mem_filter.mp mu).2)
      z (inside z (mem_filter.mp mz).2)
  refine spread (f y) fy ?_ y rfl
  refine con v hit ⟨f x,mem_filter.mpr ⟨mem_univ _,fx⟩,x,rfl,px⟩ ?_ (f y)
    (mem_filter.mpr ⟨mem_univ _,fy⟩)
  intro a ma b mb p e
  obtain ⟨i,j,fi,fj,ij⟩ := h.lift e
  have ai := (mem_filter.mp ma).2
  have bj := (mem_filter.mp mb).2
  exact ⟨j,fj,closed i (mem_filter.mpr ⟨mem_univ _,(congrArg g fi).trans ai⟩)
    j (mem_filter.mpr ⟨mem_univ _,(congrArg g fj).trans bj⟩) (spread a ai p i fi) ij⟩

theorem Projection.comp (h : Projection G H U f) (next : Projection (induced H U) K V g)
    (live : ∀ x, g x ∈ V → x ∈ U) : Projection G K V (g ∘ f) := by
  refine ⟨⟨h.fibres next.model.1,?_⟩,?_,?_⟩
  · intro x mx y my e
    obtain ⟨a,b,ga,gb,ab⟩ := next.model.2 x mx y my e
    obtain ⟨ma,mb,edge⟩ := induced_iff.mp ab
    obtain ⟨i,j,fi,fj,ij⟩ := h.model.2 a ma b mb edge
    exact ⟨i,j,(congrArg g fi).trans ga,(congrArg g fj).trans gb,ij⟩
  · intro x mx
    have gx := next.fixed x mx
    exact (congrArg g (h.fixed x (live x (gx.symm ▸ mx)))).trans gx
  intro x y mx my ne e
  have a := live (f x) mx
  have b := live (f y) my
  exact next.edge _ _ mx my ne (induced_iff.mpr
    ⟨a,b,h.edge x y a b (fun eq => ne (congrArg g eq)) e⟩)

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
