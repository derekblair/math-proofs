import MathProofs.HasseJump.BagLeafArrowMetric

/-! # Transporting indexed occurrences along an edge join -/

namespace HasseJump.Frontier.Detour.Leaf.Mark
open Finset Profile.Arrow Sum Guide

variable {n : ℕ} {I J : Type} {d : I → I → ℕ} {e : J → J → ℕ}
  {a : I} {b : J} {B : I → Area n} {C : J → Area n} {g : GuideTree n}

theorem weld_interval (p : Metric d) (q : Metric e) {R : I ⊕ J → Prop}
    (l : Interval d (fun i => R (.inl i))) (r : Interval e (fun i => R (.inr i)))
    (bridge : ∀ i j, R (.inl i) → R (.inr j) → R (.inl a) ∧ R (.inr b)) :
    Interval (weld d e a b) R := by
  rintro (i|i) (j|j) (u|u) hi hj mid <;> simp only [weld] at mid
  · exact l i j u hi hj mid
  · have := p.triangle i a j; omega
  · exact l i a u hi (bridge i j hi hj).1 (by omega)
  · exact r b j u (bridge i j hi hj).2 hj (by omega)
  · exact l a j u (bridge j i hj hi).1 hj (by omega)
  · exact r i b u hi (bridge j i hj hi).2 (by omega)
  · have := q.triangle i b j; omega
  exact r i j u hi hj mid

theorem Indexing.lift [DecidableEq I] [DecidableEq J] {P : Finset I}
    (q : Indexing d B a P g) (f : I → J) (same : ∀ x, C (f x) = B x)
    (dist : ∀ x y, e (f x) (f y) = d x y) :
    Indexing e C (f a) (P.image f) g := by
  induction q with
  | tip i =>
    rw [image_singleton,← same]
    exact .tip _
  | @fork i u v L R l r _ _ left right middle il ir =>
    rw [image_insert,image_union,← same i]
    refine .fork il ir ?_ ?_ ?_
    · intro x hx
      obtain ⟨j,m,rfl⟩ := mem_image.mp hx
      simpa only [dist] using left j m
    · intro x hx
      obtain ⟨j,m,rfl⟩ := mem_image.mp hx
      simpa only [dist] using right j m
    intro x hx y hy
    obtain ⟨j,m,rfl⟩ := mem_image.mp hx
    obtain ⟨u,h,rfl⟩ := mem_image.mp hy
    simpa only [dist] using middle j m u h

theorem unit_metric : Metric (fun _ _ : Unit => 0) := by
  constructor <;> simp

def atFork (d : I → I → ℕ) (e : J → J → ℕ) (a : I) (b : J) :=
  weld (weld (fun _ _ : Unit => 0) d () a) e (.inl ()) b

def put (W : Area n) (B : I → Area n) (C : J → Area n) :=
  Sum.elim (Sum.elim (fun _ : Unit => W) B) C

theorem atFork_index [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {h : GuideTree n}
    (p : Metric d) (q : Metric e) (l : Indexing d B a univ g) (r : Indexing e C b univ h)
    (W : Area n) : Indexing (atFork d e a b) (put W B C) (.inl (.inl ())) univ (.fork W g h) := by
  let f : I → (Unit ⊕ I) ⊕ J := fun i => .inl (.inr i)
  let t : J → (Unit ⊕ I) ⊕ J := .inr
  have il := l.lift (C := put W B C) (e := atFork d e a b) f (fun _ => rfl) (fun _ _ => rfl)
  have ir := r.lift (C := put W B C) (e := atFork d e a b) t (fun _ => rfl) (fun _ _ => rfl)
  have all : (univ : Finset ((Unit ⊕ I) ⊕ J)) =
      insert (.inl (.inl ())) (univ.image f ∪ univ.image t) := by
    ext x
    rcases x with ((x|x)|x) <;> simp [f,t]
  rw [all]
  refine Indexing.fork il ir ?_ ?_ ?_
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp [atFork,weld,f,p.self]
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp [atFork,weld,t,q.self]
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  simp only [atFork,weld,f,t]
  omega

end HasseJump.Frontier.Detour.Leaf.Mark
