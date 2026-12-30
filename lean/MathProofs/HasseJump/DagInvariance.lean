import MathProofs.HasseJump.DagQueries

/-! # Adding or removing shortcuts preserves the index

All binary walks factor through the numbered reachability order.
This includes bins below the optimum and both directions of the walk.
-/
namespace HasseJump.Clique.Slots.Syntax.Shortcut
open HasseTreedepth Param Finset
open Binary (Word)
open Orientation (optima representative bumpRank)
open scoped Classical
noncomputable section

def answer (P : Poset) (c : Column) (w : Word) : Word :=
  let j := bif c.1 then maxBumps (R := P.code.rel) univ else c.2
  let a := prefixRequest P.code.N w
  let m := (PrefixRank.fiber bit (atSize (coversB P.code.rel) j) a).card
  (digits (2*P.code.N+1) 2 m).map fun i => decide (i = 1)

variable {n k l : ℕ} {t : Term (Fin n) (Fin k)} {v : Term (Fin n) (Fin l)}

theorem order_eq (h : Valid t) (g : Valid v)
    (same : ∀ x y, Relation.TransGen (t.edge true) x y ↔ Relation.TransGen (v.edge true) x y) :
    order h = order g := by
  have eq : (matrix (source t)).lt = (matrix (source v)).lt := by
    funext x y
    exact Bool.eq_iff_iff.mpr ((matrix_rel h.parsed h.full x y).trans
      ((same x y).trans (matrix_rel g.parsed g.full x y).symm))
  exact Poset.code_injective (congrArg (PosetCode.mk n) eq)

theorem walk_order (h : Valid t) (c : Column) (hc : c.2 ≤ n) (seek : Bool) (arg : Word) :
    indexWalk (source t,c,seek,arg) =
      BinaryIndex.run (answer (order h) c) (2*n) seek arg := by
  have : IsStrictOrder _ (order h).code.rel := (order h).isPoset
  rw [walk_correct h c hc]
  apply congrArg (fun f => BinaryIndex.run f (2*n) seek arg)
  funext w
  dsimp only [Machine.reply,degree]
  erw [size_count h,Extrema.best_eq (V := Fin (order h).code.N)
    (lt := (order h).code.rel) (translated h)] <;> rfl

theorem same_walk (h : Valid t) (g : Valid v)
    (same : ∀ x y, Relation.TransGen (t.edge true) x y ↔ Relation.TransGen (v.edge true) x y)
    (c : Column) (hc : c.2 ≤ n) (seek : Bool) (arg : Word) :
    indexWalk (source t,c,seek,arg) = indexWalk (source v,c,seek,arg) := by
  rw [walk_order h c hc,walk_order g c hc,order_eq h g same]

theorem vertices_eq (h : Valid t) (i : Word) :
    vertices (source t,i) = representative (order h) (Binary.value i) := by
  change Machine.vertices ((order h).code,(indexWalk (source t,(true,0),true,i)).1) = _
  rw [walk_correct h (true,0) (Nat.zero_le _) true]
  dsimp only [degree,Bool.cond_true]
  erw [Machine.seek_word (p := order h) (translated h),Machine.word,optimal_counts h] <;> rfl

theorem rank_actual (h : Valid t) (w : List (Fin n)) :
    Binary.value (indexWalk (source t,(true,0),false,Orientation.bumpFlags (order h) w)).2 =
      bumpRank (order h) w := by
  rw [walk_correct h (true,0) (Nat.zero_le _) false]
  dsimp only [degree,Bool.cond_true,Orientation.bumpFlags]
  erw [Machine.rank_word (p := order h) (translated h),optimal_counts h] <;> rfl

/-- The second tape can have different colours, links and cuts. It
recovers the index from the actual bumps of the first tape's output. -/
theorem rerank (h : Valid t) (g : Valid v)
    (same : ∀ x y, Relation.TransGen (t.edge true) x y ↔ Relation.TransGen (v.edge true) x y)
    (i : Word) (hi : Binary.value i < (optima (order h)).card) :
    ∃ w ∈ minJumpExts (R := (order h).code.rel) univ,
      vertices (source t,i) = w.map Fin.val ∧
      Binary.value (indexWalk (source v,(true,0),false,Orientation.bumpFlags (order h) w)).2 =
        Binary.value i := by
  obtain ⟨w,hw,out,r⟩ := vertices_correct h i hi
  refine ⟨w,hw,out,?_⟩
  erw [← same_walk h g same (true,0) (Nat.zero_le _) false,rank_actual h]
  exact r

theorem same_list (h : Valid t) (g : Valid v)
    (same : ∀ x y, Relation.TransGen (t.edge true) x y ↔ Relation.TransGen (v.edge true) x y)
    (i j : Word) (hi : Binary.value i < (optima (order h)).card)
    (hj : Binary.value j < (optima (order g)).card) :
    vertices (source t,i) = vertices (source v,j) ↔ Binary.value i = Binary.value j := by
  have eq := order_eq h g same
  have transfer : vertices (source v,j) = vertices (source t,j) := by
    rw [vertices_eq g,vertices_eq h,eq]
  rw [transfer]
  rw [← eq] at hj
  constructor
  · intro e
    obtain ⟨a,_,ea,ra⟩ := vertices_correct h i hi
    obtain ⟨b,_,eb,rb⟩ := vertices_correct h j hj
    have ab : a = b := List.map_injective_iff.mpr Fin.val_injective
      (ea.symm.trans (e.trans eb))
    exact ra.symm.trans ((congrArg (bumpRank (order h)) ab).trans rb)
  · intro e
    rw [vertices_eq h,vertices_eq h,e]

end
end HasseJump.Clique.Slots.Syntax.Shortcut
