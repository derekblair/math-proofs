import MathProofs.HasseJump.BagLeafArrowPieces
import MathProofs.HasseJump.BagProfileArrow
import MathProofs.HasseJump.BagLeafPrune

/-! # Soundness of local arrows with neutral pieces

Only the marks at neighbouring positions and the neutral component
queries enter the rule. The finite metric indexes the retained bags.
The last step attaches a branch only when some name is still missing.
-/

namespace HasseJump.Frontier.Detour.Leaf.Mark
open Finset Guide Profile.Arrow

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A : Area n}
  {g : GuideTree n} {s : Target n} {I : Type} {d : I → I → ℕ}
  {B : I → Area n} {f : Fin n → I → I} {x : Fin n}

theorem assemble (sym : ∀ x y, G x y = G y x) (fit : Fits U A k s g)
    (link : g.Linked) (sub : g.names ⊆ U) (edges : g.Covers G)
    (pieces : ∀ x ∈ U, x ∉ g.names → Piece G U A k g x) :
    ∃ z, Fixed U A k s z ∧ z.Linked ∧ z.names = U ∧ z.Covers G ∧ z.bag = g.bag := by
  have fill (F : Area n) (scope : F ⊆ U) : ∃ z, Ready G U A k g z ∧ F ⊆ z.names := by
    induction F using Finset.induction_on with
    | empty => exact ⟨g,.start link sub edges,empty_subset _⟩
    | insert x F _ ih =>
      obtain ⟨i,j⟩ := insert_subset_iff.mp scope
      obtain ⟨z,p,h⟩ := ih j
      by_cases hit : x ∈ z.names
      · exact ⟨z,p,insert_subset hit h⟩
      obtain ⟨w,q,up,m⟩ := p.next sym hit (pieces x i (fun a => hit (p.base a)))
      exact ⟨w,q,insert_subset m (h.trans up)⟩
  obtain ⟨z,p,h⟩ := fill U subset_rfl
  exact ⟨z,fixed_iff.mpr ⟨g,fit,p.grafts⟩,p.linked,Subset.antisymm p.inside h,
    p.cover,p.grafts.root⟩

/-- A fixed point outside the real bag is neutral. The whole residual
component must be neutral there and have a successful unrestricted row. -/
structure Rules (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ)
    (d : I → I → ℕ) (B : I → Area n) (f : Fin n → I → I) : Prop where
  arrows : ∀ x ∈ U, Local d (f x)
  real : ∀ x ∈ U, ∀ i, x ∈ B i → f x i = i
  agree : ∀ x ∈ U, ∀ i j, d i j = 1 → f x i = i → f x j = j → (x ∈ B i ↔ x ∈ B j)
  edge : ∀ x ∈ U, ∀ y ∈ U, G x y = true → ∀ i j, d i j = 1 → f y i = j → f x j ≠ i
  neutral : ∀ x ∈ U, ∀ i, f x i = i → x ∉ B i →
    let C := sideOf (induced G U) univ (B i) x
    (∀ y ∈ C, f y i = i) ∧ Disjoint C A ∧ (B i,B i ∪ C) ∈ hidden G U k

theorem Rules.every (p : Rules G U A k d B f) (tree : Metric d) (hx : x ∈ U)
    {i j : I} (actual : x ∈ B i) (fixed : f x j = j) : x ∈ B j := by
  have e := (p.arrows x hx).uniform tree (fun v => x ∈ B v)
    (fun a b adj h z => propext (p.agree x hx a b adj h z)) i j (p.real x hx i actual) fixed
  exact Eq.mp e actual

theorem Rules.convex (p : Rules G U A k d B f) (tree : Metric d) (hx : x ∈ U)
    {i j u : I} (a : x ∈ B i) (b : x ∈ B j) (mid : d i u + d u j = d i j) :
    x ∈ B u :=
  p.every tree hx a ((p.arrows x hx).convex tree (p.real x hx i a) (p.real x hx j b) mid)

variable [Fintype I] [Nonempty I]

theorem Rules.covers (p : Rules G U A k d B f) (tree : Metric d) (sub : g.names ⊆ U)
    (host : ∀ i, B i ∈ g.bags) (seen : ∀ x ∈ g.names, ∃ i, x ∈ B i) : g.Covers G := by
  intro a ha b hb e
  obtain ⟨i,u,v⟩ := (p.arrows a (sub ha)).meet (p.arrows b (sub hb)) tree
    (p.edge a (sub ha) b (sub hb) e)
  obtain ⟨_,ma⟩ := seen a ha
  obtain ⟨_,mb⟩ := seen b hb
  exact ⟨_,host i,p.every tree (sub ha) ma u,p.every tree (sub hb) mb v⟩

theorem Rules.piece (p : Rules G U A k d B f) (tree : Metric d) (sub : g.names ⊆ U)
    (host : ∀ i, B i ∈ g.bags) (seen : ∀ y ∈ g.names, ∃ i, y ∈ B i)
    (hx : x ∈ U) (miss : x ∉ g.names) : Piece G U A k g x := by
  obtain ⟨i,fixed⟩ := (p.arrows x hx).fixed tree
  have off : x ∉ B i := fun j => miss (GuideTree.subset_names_of_bag (host i) j)
  obtain ⟨all,away,hit⟩ := p.neutral x hx i fixed off
  refine ⟨B i,host i,disjoint_left.mpr ?_,away,hit⟩
  intro y hy present
  obtain ⟨_,m⟩ := seen y present
  exact (mem_sdiff.mp (sideOf_subset _ _ _ hy)).2
    (p.every tree (sub present) m (all y hy))

theorem Rules.sound (sym : ∀ x y, G x y = G y x) (p : Rules G U A k d B f)
    (tree : Metric d) (fit : Fits U A k s g) (link : g.Linked) (sub : g.names ⊆ U)
    (host : ∀ i, B i ∈ g.bags) (seen : ∀ x ∈ g.names, ∃ i, x ∈ B i) :
    (g.bag,U) ∈ raw G U A k s := by
  obtain ⟨z,good,l,all,c,root⟩ := assemble sym fit link sub (p.covers tree sub host seen)
    (fun _ hx miss => p.piece tree sub host seen hx miss)
  refine (mem_fixedRows sym).mpr ⟨z,good,⟨all.le,l,?_⟩,Prod.ext root.symm all.symm⟩
  intro x hx y e
  obtain ⟨_,hy,edge⟩ := induced_iff.mp e
  exact c x (mem_sdiff.mp hx).1 y (all.symm ▸ hy) edge

end HasseJump.Frontier.Detour.Leaf.Mark
