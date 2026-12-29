import MathProofs.HasseJump.ExpressionProbeService

/-! # A forced reply when the prescribed terminals dominate the graph

If a feasible side has no crossing edges, the optimal price is zero.
When every nonterminal has a terminal neighbour this also determines
the side and hence the entire numerical reply, regardless of ties.
-/

namespace HasseJump.Clique.Search.Probe
open HasseTreedepth Param Finset
open Cuts.Numeric (code)
open Profiles (target)

theorem rank_zero_iff {V : Type} [DecidableEq V] [Fintype V] {G : V → V → Prop}
    [DecidableRel G] (S : Finset V) :
    cutRank G S = 0 ↔ ∀ x ∈ S, ∀ y ∉ S, ¬ G x y := by
  let A := crossMatrix G S (univ \ S)
  change A.rank = 0 ↔ _
  constructor
  · intro h x hx y hy e
    rw [Matrix.rank_eq_finrank_span_cols,Submodule.finrank_eq_zero] at h
    let j : ↥(univ \ S) := ⟨y,mem_sdiff.mpr ⟨mem_univ _,hy⟩⟩
    have m : A.col j ∈ Submodule.span (ZMod 2) (Set.range A.col) :=
      Submodule.subset_span ⟨j,rfl⟩
    rw [h,Submodule.mem_bot] at m
    have bit := congrFun m ⟨x,hx⟩
    change (if G x y then (1 : ZMod 2) else 0) = 0 at bit
    rw [if_pos e] at bit
    exact one_ne_zero bit
  · intro h
    have eq : A = 0 := by
      apply Matrix.ext
      intro i j
      exact if_neg (h _ i.property _ (mem_sdiff.mp j.property).2)
    rw [eq,Matrix.rank_zero]

theorem Numeric.flat_reply {f : Numeric.Service} (ok : Numeric.Returns f) (p : Poset)
    (T S : Finset (Fin p.code.N))
    (cover : ∀ x, ∃ y ∈ T, x = y ∨ target false p x y)
    (flat : ∀ x y, target false p x y → (x ∈ S ↔ y ∈ S)) :
    f (p,code T,code (T ∩ S)) = (code S,[],[]) := by
  obtain ⟨a,⟨cert,_,price⟩,reply⟩ := ok p T (T ∩ S) inter_subset_left
  have zero : cutRank (target false p) S = 0 := (rank_zero_iff S).mpr
    fun x hx y hy e => hy ((flat x y e).mp hx)
  have rank : cutRank (target false p) a.side = 0 :=
    Nat.eq_zero_of_le_zero ((cert.minimum S rfl).trans_eq zero)
  have no := (rank_zero_iff a.side).mp rank
  have side : a.side = S := by
    ext x
    obtain ⟨y,m,h⟩ := cover x
    have fixed : y ∈ a.side ↔ y ∈ S := by
      have eq : y ∈ T ∩ a.side ↔ y ∈ T ∩ S := by rw [cert.1]
      simpa only [mem_inter,m,true_and] using eq
    rcases h with rfl | edge
    · exact fixed
    have eq : x ∈ a.side ↔ y ∈ a.side :=
      ⟨fun hx => Classical.byContradiction fun hy => no x hx y hy edge,
       fun hy => Classical.byContradiction fun hx => no y hy x hx (Cuts.reverse false p rfl x y edge)⟩
    exact (eq.trans fixed).trans (flat x y edge).symm
  rw [Answer.price,rank,max_le_iff] at price
  have near := card_eq_zero.mp (Nat.eq_zero_of_le_zero price.1)
  have far := card_eq_zero.mp (Nat.eq_zero_of_le_zero price.2)
  rw [reply,Numeric.encode,side,near,far]
  simp [code,Frontier.Exact.row,Frontier.listing]

end HasseJump.Clique.Search.Probe
