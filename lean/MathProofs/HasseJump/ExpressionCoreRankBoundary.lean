import MathProofs.HasseJump.ExpressionCoreRankSearch
import MathProofs.HasseJump.ExpressionCoreConnected
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The crossing edges of a low-rank side have few centres

A column basis meets the neighbourhood of every nonzero row. Thus
every crossing edge has both ends within two steps of some basis
vertex. Once these local memberships and a root bit are known, the
entire side is determined in a connected graph.
-/

namespace HasseJump.Clique.Search.Cores.Traces
open HasseTreedepth Param Finset
open Profiles (target)
open Probe (cutRank crossMatrix)
open Frontier.Exact.Blocks (group mem_group label closed_eq)

section
variable {V : Type} [Fintype V] [DecidableEq V] (G : V → V → Prop) [DecidableRel G]

def neighbors (v : V) := univ.filter (G v)

def vicinity (v : V) := (neighbors G v).biUnion fun y => insert y (neighbors G y)

theorem vicinity_size (D : ℕ) (deg : ∀ v, (neighbors G v).card ≤ D) (v : V) :
    (vicinity G v).card ≤ D*(D+1) := by
  refine (card_biUnion_le_card_mul _ _ (D+1) ?_).trans (Nat.mul_le_mul_right _ (deg v))
  exact fun y _ => (card_insert_le _ _).trans (Nat.succ_le_succ (deg y))

theorem centers (S : Finset V) :
    ∃ T : Finset V, T.card = cutRank G S ∧
      ∀ x ∈ S, ∀ y ∉ S, G x y → ∃ z ∈ T, G x z := by
  let M := crossMatrix G S (univ \ S)
  obtain ⟨I,a,ha,sp,ind⟩ := exists_linearIndependent' (ZMod 2) M.col
  let : Fintype I := Fintype.ofInjective a ha
  let f := fun i => (a i).val
  have inj : Function.Injective f := fun _ _ e => ha (Subtype.ext e)
  refine ⟨univ.image f,?_,?_⟩
  · change _ = M.rank
    rw [card_image_of_injective _ inj,card_univ,Matrix.rank_eq_finrank_span_cols,← sp,
      finrank_span_eq_card ind]
  intro x hx y hy edge
  by_contra none
  let u : ↥S := ⟨x,hx⟩
  let v : ↥(univ \ S) := ⟨y,mem_sdiff.mpr ⟨mem_univ _,hy⟩⟩
  have mem : M.col v ∈ Submodule.span (ZMod 2) (Set.range (M.col ∘ a)) := by
    rw [sp]
    exact Submodule.subset_span ⟨v,rfl⟩
  have zero : M.col v u = 0 := by
    refine Submodule.span_induction (p := fun (w : ↥S → ZMod 2) _ => w u = 0)
      ?_ rfl ?_ ?_ mem
    · rintro _ ⟨i,rfl⟩
      exact ite_eq_right (fun e => none ⟨f i,mem_image_of_mem f (mem_univ i),e⟩)
    · intro l r _ _ hl hr
      rw [Pi.add_apply,hl,hr,add_zero]
    · intro c w _ hw
      rw [Pi.smul_apply,hw,smul_zero]
  change (if G x y then (1 : ZMod 2) else 0) = 0 at zero
  exact one_ne_zero ((ite_eq_left edge).symm.trans zero)

def Confined (S R : Finset V) :=
  ∀ x ∈ S, ∀ y ∉ S, G x y → x ∈ R ∧ y ∈ R

def zone (T : Finset V) := T.biUnion (vicinity G)

theorem cover (sym : ∀ x y, G x y → G y x) (S : Finset V) :
    ∃ T : Finset V, T.card = cutRank G S ∧ Confined G S (zone G T) := by
  obtain ⟨T,sz,hit⟩ := centers G S
  refine ⟨T,sz,fun x hx y hy e => ?_⟩
  obtain ⟨z,hz,xz⟩ := hit x hx y hy e
  have m : x ∈ neighbors G z := mem_filter.mpr ⟨mem_univ _,sym _ _ xz⟩
  exact ⟨mem_biUnion.mpr ⟨z,hz,mem_biUnion.mpr ⟨x,m,mem_insert_self _ _⟩⟩,
    mem_biUnion.mpr ⟨z,hz,mem_biUnion.mpr ⟨x,m,mem_insert_of_mem
      (mem_filter.mpr ⟨mem_univ _,e⟩)⟩⟩⟩

end

variable {p : Poset} {A B R : Finset (Fin p.code.N)}

theorem confined_eq (con : Connected p)
    (a : Confined (target false p) A R) (b : Confined (target false p) B R)
    (agree : ∀ x ∈ R, x ∈ A ↔ x ∈ B)
    (root : ∃ r : Fin p.code.N, r ∈ A ↔ r ∈ B) : A = B := by
  obtain ⟨r,init⟩ := root
  let E := univ.filter fun x => x ∈ A ↔ x ∈ B
  have same (x) : x ∈ E ↔ (x ∈ A ↔ x ∈ B) := by simp [E]
  have sub : E ⊆ group p (label p r.val) := fun x _ => (mem_group p _ x).mpr (con x r)
  have closed (x) (hx : x ∈ E) (y) (e : HasseAdj p.code.rel x y) : y ∈ E := by
    apply (same y).mpr
    have s := (same x).mp hx
    by_cases m : y ∈ R
    · exact agree y m
    have propagate (S) (h : Confined (target false p) S R) : x ∈ S ↔ y ∈ S :=
      ⟨fun inX => Classical.byContradiction fun out => m (h x inX y out e).2,
       fun inY => Classical.byContradiction fun out => m (h y inY x out (Or.symm e)).1⟩
    exact (propagate A a).symm.trans (s.trans (propagate B b))
  have full := closed_eq p sub closed ⟨r,(same r).mpr init⟩
  ext x
  apply (same x).mp
  rw [← full]
  exact (mem_group p _ _).mpr (con x r)

end HasseJump.Clique.Search.Cores.Traces
