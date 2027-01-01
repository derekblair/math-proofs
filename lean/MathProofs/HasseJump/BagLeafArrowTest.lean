import MathProofs.HasseJump.BagLeafArrowFrame

/-! # Exact comparison on one expansion by the original arrow rules

Nonempty full rows are equivalent to a choice of real bags and the
prescribed arrows. Minimizing the retained set can change the root.
Every passing assignment, however, realizes its own proposed root.
-/

namespace HasseJump.Frontier.Detour.Leaf.Mark
open Finset Guide Profile.Arrow

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A : Area n}
  {s : Target n} {x : Fin n} {I : Type} {d : I → I → ℕ} {i : I}
  {B : I → Area n} {f h : Fin n → I → I}

def passes [DecidableEq I] [Fintype I] (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ)
    (s : Target n) (d : I → I → ℕ) (i : I) :=
  ∃ g B f, Fits U A k s g ∧ Indexing d B i univ g ∧ Prescribed G U A k d B f

def full (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (s : Target n) :=
  (raw G U A k s).filter (fun v => v.2 = U)

theorem Frame.test_iff [DecidableEq I] [Fintype I] (sym : ∀ x y, G x y = G y x)
    (m : Frame s d i) : passes G U A k s d i ↔ (full G U A k s).Nonempty := by
  constructor
  · rintro ⟨g,B,f,fit,q,p⟩
    letI : Nonempty I := ⟨i⟩
    exact ⟨(B i,U),mem_filter.mpr ⟨q.accepts sym m.1 fit p.1,rfl⟩⟩
  rintro ⟨v,hv⟩
  obtain ⟨rowV,all⟩ := mem_filter.mp hv
  obtain ⟨z,good,ok,rfl⟩ := (mem_fixedRows sym).mp rowV
  obtain ⟨g,fit,graft⟩ := fixed_iff.mp good
  have w : Witness G U A k s g z := ⟨fit,graft,ok.2.1,all,ok.covers sym⟩
  obtain ⟨b,t,w',p⟩ := w.minimize sym
  obtain ⟨B,q,cv⟩ := m.2 U A k b w'.fit (retained_link w'.grafts w'.linked)
  obtain ⟨f,u⟩ := w'.direct sym p m.1 q cv
  exact ⟨b,B,f,w'.fit,q,u⟩

variable [Fintype I] [Nonempty I]

theorem Prescribed.unique (tree : Metric d) (p : Prescribed G U A k d B f)
    (q : Prescribed G U A k d B h) (hx : x ∈ U) : f x = h x :=
  unique_flow tree (p.1.arrows x hx) (q.1.arrows x hx)
    (fun j => (p.2 x hx j).trans (q.2 x hx j).symm) ((p.1.arrows x hx).fixed tree)

theorem Prescribed.component (sym : ∀ x y, G x y = G y x) (tree : Metric d)
    (p : Prescribed G U A k d B f) (hx : x ∈ U) (off : x ∉ B i) :
    ∀ y ∈ sideOf (induced G U) univ (B i) x, f y i = f x i := by
  classical
  let C := sideOf (induced G U) univ (B i) x
  by_cases fix : f x i = i
  · rw [fix]
    exact (p.1.neutral x hx i fix off).1
  have missing (y : Fin n) (u : y ∈ C) : f y i ≠ i := by
    intro eq
    have h := ((p.2 y (sideOf_induced_subset hx u) i).mp eq).resolve_left
      (mem_sdiff.mp (sideOf_subset _ _ _ u)).2
    rw [sideOf.same (induced_sym sym) (mem_sdiff.mpr ⟨mem_univ _,off⟩) u] at h
    exact fix ((p.2 _ hx _).mpr (.inr h))
  let D := C.filter fun y => f y i = f x i
  have guard : Select.Guards (induced G U) D (B i) := by
    intro y hy z hz edge
    by_cases hit : z ∈ B i
    · exact .inr hit
    obtain ⟨m,a⟩ := mem_filter.mp hy
    have b := sideOf_edge (induced_sym sym) edge m hit ⟨x,mem_sdiff.mpr ⟨mem_univ _,off⟩,rfl⟩
    obtain ⟨u,v,e⟩ := induced_iff.mp edge
    have l := p.1.arrows y u
    have r := p.1.arrows z v
    obtain ⟨j,w,t⟩ := l.meet r tree (p.1.edge y u z v e)
    have eq := tree.unique j i _ _ (r.move i (missing z b)) (l.move i (missing y m))
      (r.closer tree t i (missing z b)) (l.closer tree w i (missing y m))
    exact (hz (mem_filter.mpr ⟨b,eq.trans a⟩)).elim
  have inside := Guide.Guards.confine guard (mem_filter.mpr ⟨mem_sideOf_self off,rfl⟩) off
  exact fun _ m => (mem_filter.mp (inside m)).2

theorem Prescribed.forced (sym : ∀ x y, G x y = G y x) (tree : Metric d)
    (p : Prescribed G U A k d B f) (hx : x ∈ U) (off : x ∉ B i)
    {y : Fin n} (hy : y ∈ sideOf (induced G U) univ (B i) x) (boundary : y ∈ A) :
    f x i ≠ i ∧ ∃ j, y ∈ B j ∧ ∀ u, y ∈ B u → d u (f x i) < d u i := by
  have miss : f x i ≠ i := fun eq =>
    disjoint_left.mp (p.1.neutral _ hx _ eq off).2.1 hy boundary
  have same := p.component sym tree hx off y hy
  have yu := sideOf_induced_subset hx hy
  have l := p.1.arrows y yu
  obtain ⟨j,h⟩ := l.fixed tree
  have real : y ∈ B j := by
    by_contra absent
    exact disjoint_left.mp (p.1.neutral _ yu _ h absent).2.1 (mem_sideOf_self absent) boundary
  refine ⟨miss,j,real,?_⟩
  intro u m
  rw [← same]
  exact l.closer tree (p.1.real y yu _ m) i (fun eq => miss (same.symm.trans eq))

end HasseJump.Frontier.Detour.Leaf.Mark
