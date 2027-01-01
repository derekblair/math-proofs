import MathProofs.HasseJump.BagProfileBlock

/-! # Directions on a retained tree

A fixed point is either a real bag occurrence or a place to hang a
component. A nonfixed point directs the name to an adjacent position.
Only neighbouring positions are compared. The tree is supplied by its
distance laws, with the step towards a chosen root unique.
-/

namespace HasseJump.Frontier.Profile.Arrow
open Finset

variable {I : Type} {d : I → I → ℕ} {f g : I → I}

structure Metric (d : I → I → ℕ) : Prop where
  self : ∀ x, d x x = 0
  sym : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  step : ∀ x y, x ≠ y → ∃ z, d x z = 1 ∧ d y z < d y x
  toward : ∀ r x y, d x y = 1 → d r y ≤ d r x → d r y < d r x
  unique : ∀ r x y z, d x y = 1 → d x z = 1 →
    d r y < d r x → d r z < d r x → y = z

structure Local (d : I → I → ℕ) (f : I → I) : Prop where
  move : ∀ x, f x ≠ x → d x (f x) = 1
  across : ∀ x y, d x y = 1 → f x ≠ x → f x ≠ y → f y = x
  back : ∀ x y, d x y = 1 → f x = y → f y ≠ x

theorem Local.fixed [Fintype I] [Nonempty I] (h : Local d f) (t : Metric d) :
    ∃ x, f x = x := by
  classical
  by_contra! none
  obtain ⟨r⟩ := ‹Nonempty I›
  let A := univ.filter fun x => d r x < d r (f x)
  have start : r ∈ A := by
    apply mem_filter.mpr
    exact ⟨mem_univ _,by rw [t.self,h.move r (none r)]; decide⟩
  obtain ⟨x,m,far⟩ := exists_max_image A (d r) ⟨r,start⟩
  have up := (mem_filter.mp m).2
  have edge := h.move x (none x)
  have next := h.move (f x) (none _)
  have down : d r (f (f x)) ≤ d r (f x) := by
    by_contra! more
    exact (not_le.mpr up) (far _ (mem_filter.mpr ⟨mem_univ _,more⟩))
  exact h.back _ _ edge rfl
    (t.unique r (f x) _ _ next ((t.sym _ _).trans edge) (t.toward _ _ _ next down) up)

theorem Local.closer (h : Local d f) (t : Metric d) {r : I} (root : f r = r)
    (x : I) (missing : f x ≠ x) : d r (f x) < d r x := by
  by_contra! far
  have ne : x ≠ r := fun eq => missing (eq.symm ▸ root)
  obtain ⟨z,e,lt⟩ := t.step x r ne
  have nz : f x ≠ z := by intro eq; rw [eq] at far; omega
  have rev := h.across x z e missing nz
  have diff : f z ≠ z := by rw [rev]; intro eq; rw [eq,t.self] at e; omega
  have near := Local.closer h t root z diff
  rw [rev] at near
  omega
termination_by d r x
decreasing_by exact lt

theorem Local.convex (h : Local d f) (t : Metric d) {x y z : I}
    (a : f x = x) (b : f y = y) (between : d x z + d z y = d x y) : f z = z := by
  by_contra miss
  have l := h.closer t a z miss
  have r := h.closer t b z miss
  rw [t.sym y (f z),t.sym y z] at r
  have bound := t.triangle x (f z) y
  omega

theorem Local.uniform (h : Local d f) (t : Metric d) {α : Type} (colour : I → α)
    (same : ∀ x y, d x y = 1 → f x = x → f y = y → colour x = colour y)
    (x y : I) (a : f x = x) (b : f y = y) : colour x = colour y := by
  by_cases eq : x = y
  · rw [eq]
  obtain ⟨z,e,lt⟩ := t.step x y eq
  have bound := t.triangle x z y
  have mid := h.convex t a b (z := z) (by rw [t.sym y z,t.sym y x] at lt; omega)
  exact (same x z e a mid).trans (Local.uniform h t colour same z y mid b)
termination_by d y x
decreasing_by exact lt

theorem Local.meet [Fintype I] [Nonempty I] (h : Local d f) (q : Local d g)
    (t : Metric d) (ok : ∀ x y, d x y = 1 → g x = y → f y ≠ x) :
    ∃ x, f x = x ∧ g x = x := by
  classical
  obtain ⟨a,ma⟩ := h.fixed t
  obtain ⟨b,mb⟩ := q.fixed t
  let A := univ.filter fun x => f x = x
  have mem : a ∈ A := mem_filter.mpr ⟨mem_univ _,ma⟩
  obtain ⟨x,m,least⟩ := exists_min_image A (d b) ⟨a,mem⟩
  have fx := (mem_filter.mp m).2
  refine ⟨x,fx,?_⟩
  by_contra miss
  have edge := q.move x miss
  have near := q.closer t mb x miss
  have out : f (g x) ≠ g x :=
    fun eq => (not_le.mpr near) (least _ (mem_filter.mpr ⟨mem_univ _,eq⟩))
  exact miss (fx.symm.trans (h.across _ _ ((t.sym _ _).trans edge) out
    (ok x _ edge rfl))).symm

end HasseJump.Frontier.Profile.Arrow
