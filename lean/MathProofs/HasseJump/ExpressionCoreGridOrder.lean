import MathProofs.HasseJump.ExpressionCoreGridOrderRows

/-! # Height-two orders on grids with arbitrarily long tails

Orient all edges from even to odd distance from the origin. Every
comparison is a cover, so the undirected diagram recovers the prescribed
graph exactly. The path starts at distance one.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open HasseTreedepth Param
open Profiles (target quotient)

variable {m n : ℕ}

private def level : ((Fin m × Fin m) ⊕ Fin n) → ℕ
  | .inl x => (x.1.val+x.2.val) % 2
  | .inr i => (i.val+1) % 2

private theorem level_le (x : (Fin m × Fin m) ⊕ Fin n) : level x ≤ 1 := by
  cases x <;> simp only [level] <;> omega

private theorem cross {x y : (Fin m × Fin m) ⊕ Fin n} (h : Tail x y) :
    Tail y x ∧ level x ≠ level y := by
  cases x <;> cases y <;> simp only [Tail,Adj,level,Fin.ext_iff] at * <;> omega

/-- The grid has side length `m`. The `n` extra vertices form a single
path attached at the origin. Every order in this family has distinct
profiles, independently of the length of the path. -/
theorem family (m n : ℕ) (hm : 3 ≤ m) :
    ∃ (p : Poset) (f : ((Fin m × Fin m) ⊕ Fin n) ≃ Fin p.code.N),
      (∀ x y, target false p (f x) (f y) ↔ Tail x y) ∧ Connected p ∧
      (quotient p).code.N = p.code.N ∧ p.code.height ≤ 2 ∧ Degree p 4 ∧
      p.code.N = m*m+n := by
  classical
  let f := Fintype.equivFinOfCardEq (show Fintype.card ((Fin m × Fin m) ⊕ Fin n) = m*m+n by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin])
  let R (a b : Fin (m*m+n)) := Tail (f.symm a) (f.symm b) ∧ level (f.symm a) < level (f.symm b)
  let c : PosetCode := ⟨m*m+n,fun a b => decide (R a b)⟩
  have read (a b : Fin (m*m+n)) : c.rel a b ↔ R a b := decide_eq_true_iff
  have noChain (a b d) (u : c.rel a b) (v : c.rel b d) : False := by
    have := ((read _ _).mp u).2
    have := ((read _ _).mp v).2
    have := level_le (f.symm d)
    omega
  let p : Poset := ⟨c,{
    irrefl := fun a u => lt_irrefl _ ((read _ _).mp u).2
    trans := fun a b d u v => (noChain a b d u v).elim }⟩
  have short : p.code.height ≤ 2 :=
    PosetCode.height_le (heightLE_of_rank (fun a => level (f.symm a)) 1
      (fun a b u => ((read a b).mp u).2) (fun a => level_le (f.symm a)))
  have arc (x y) : Covers p.code.rel (f x) (f y) ↔ Tail x y ∧ level x < level y := by
    have eq : Covers c.rel (f x) (f y) ↔ R (f x) (f y) :=
      ⟨fun h => (read _ _).mp h.1,
        fun h => ⟨(read _ _).mpr h,fun z => noChain _ z _⟩⟩
    simpa only [R,Equiv.symm_apply_apply] using eq
  have adj (x y) : target false p (f x) (f y) ↔ Tail x y := by
    change Covers p.code.rel (f x) (f y) ∨ Covers p.code.rel (f y) (f x) ↔ _
    rw [arc,arc]
    refine ⟨fun e => e.elim And.left (fun z => (cross z.1).1),fun h => ?_⟩
    rcases (cross h).2.lt_or_gt with l|r
    · exact .inl ⟨h,l⟩
    · exact .inr ⟨(cross h).1,r⟩
  exact ⟨p,f,adj,connected_of_tail (p := p) f adj hm,distinct_profiles (p := p) f adj hm,
    short,degree_of_tail (p := p) f adj,rfl⟩

end HasseJump.Clique.Search.Cores.Traces.Grid
