import MathProofs.HasseJump.BagLeafArrowFlow
import MathProofs.HasseJump.BagLeafArrowTrace
import MathProofs.HasseJump.BagLeafArrowReduce

/-! # Minimal retained sets and the convexity of neutral positions

Minimize the number of distinct retained names on the fixed expansion.
At two neutral positions the components coincide. Every neighbour
outside this common component belongs to both bags, so every position
between them is neutral as well.
-/

namespace HasseJump.Frontier.Detour.Leaf.Mark
open Finset Guide Profile.Arrow

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A V W : Area n}
  {g z : GuideTree n} {s : Target n} {x : Fin n}
  {I : Type} {d : I → I → ℕ} {B : I → Area n}

def Occupied (G : Fin n → Fin n → Bool) (U A V : Area n) (x : Fin n) :=
  x ∈ V ∨ Disjoint (sideOf (induced G U) univ V x) A

def Reduced (G : Fin n → Fin n → Bool) (U A : Area n) (g : GuideTree n) :=
  ∀ V ∈ g.bags, ∀ x ∈ g.names, Occupied G U A V x → x ∈ V

theorem Witness.minimize {g z : GuideTree n} (sym : ∀ x y, G x y = G y x) (w : Witness G U A k s g z) :
    ∃ b t, Witness G U A k s b t ∧ Reduced G U A b := by
  by_cases p : Reduced G U A g
  · exact ⟨g,z,w,p⟩
  unfold Reduced at p
  push Not at p
  obtain ⟨V,m,x,h,occ,off⟩ := p
  obtain ⟨b,t,q,lt⟩ := w.reduce sym m (fits_subset w.fit h) off (occ.resolve_left off) h
  exact Witness.minimize sym q
termination_by g.names.card
decreasing_by exact lt

theorem Reduced.away (sym : ∀ x y, G x y = G y x) (p : Reduced G U A g)
    (m : V ∈ g.bags) (off : x ∉ V) (occ : Occupied G U A V x) :
    Disjoint (sideOf (induced G U) univ V x) g.names := by
  refine disjoint_left.mpr fun y hy real => ?_
  have eq := sideOf.same (induced_sym sym) (mem_sdiff.mpr ⟨mem_univ _,off⟩) hy
  exact (mem_sdiff.mp (sideOf_subset _ _ _ hy)).2
    (p V m y real (.inr (eq.symm ▸ occ.resolve_left off)))

theorem stays (sym : ∀ x y, G x y = G y x) (off : x ∉ V)
    (clear : Disjoint (sideOf (induced G U) univ V x) W) :
    sideOf (induced G U) univ V x ⊆ sideOf (induced G U) univ W x := by
  let C := sideOf (induced G U) univ V x
  let D := sideOf (induced G U) univ W x
  have a : x ∈ C := mem_sideOf_self off
  have b : x ∉ W := disjoint_left.mp clear a
  have cut : Select.Guards (induced G U) (C ∩ D) V := by
    intro i hi j hj e
    by_cases hit : j ∈ V
    · exact .inr hit
    obtain ⟨u,v⟩ := mem_inter.mp hi
    have r := sideOf_edge (induced_sym sym) e u hit ⟨x,mem_sdiff.mpr ⟨mem_univ _,off⟩,rfl⟩
    have q := sideOf_edge (induced_sym sym) e v (disjoint_left.mp clear r)
      ⟨x,mem_sdiff.mpr ⟨mem_univ _,b⟩,rfl⟩
    exact (hj (mem_inter.mpr ⟨r,q⟩)).elim
  exact (Guide.Guards.confine cut (mem_inter.mpr ⟨a,mem_sideOf_self b⟩) off).trans inter_subset_right

theorem Reduced.interval (sym : ∀ x y, G x y = G y x) (p : Reduced G U A g)
    (host : ∀ i, B i ∈ g.bags) (real : ∀ y, Interval d (fun i => y ∈ B i)) (x : Fin n) :
    Interval d (fun i => Occupied G U A (B i) x) := by
  intro i j u a b mid
  have sub (v : I) : B v ⊆ g.names := GuideTree.subset_names_of_bag (host v)
  by_cases seen : x ∈ g.names
  · exact .inl (real x i j u (p _ (host i) x seen a) (p _ (host j) x seen b) mid)
  have off (v : I) : x ∉ B v := fun m => seen (sub v m)
  have away := p.away sym (host i) (off i) a
  have inside := stays sym (off i) (Disjoint.mono_right (sub j) away)
  let C := sideOf (induced G U) univ (B i) x
  have barrier : Select.Guards (induced G U) C (B u) := by
    intro y hy w hw e
    right
    apply real w i j u _ _ mid
    · exact Classical.byContradiction fun h => hw (sideOf_edge (induced_sym sym) e hy h
        ⟨x,mem_sdiff.mpr ⟨mem_univ _,off i⟩,rfl⟩)
    by_contra h
    have m := sideOf_edge (induced_sym sym) e (inside hy) h
      ⟨x,mem_sdiff.mpr ⟨mem_univ _,off j⟩,rfl⟩
    exact hw (stays sym (off j) (Disjoint.mono_right (sub i) (p.away sym (host j) (off j) b)) m)
  exact .inr (Disjoint.mono_left (Guide.Guards.confine barrier
    (mem_sideOf_self (off i)) (off u)) (a.resolve_left (off i)))

end HasseJump.Frontier.Detour.Leaf.Mark
