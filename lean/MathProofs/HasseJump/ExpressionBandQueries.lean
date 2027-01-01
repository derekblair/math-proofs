import MathProofs.HasseJump.ExpressionBandCost

/-! # Direct queries on the expanded directed tape

Use the directed links as written. A comparison with the undirected
minimum-palette procedure covers both directions of every valid column,
including the optimum column and arguments outside the indexing range.
-/

namespace HasseJump.Clique.Search.Band
open HasseTreedepth Param
open Slots.Syntax hiding palette
open Binary (Word)
open scoped Classical
noncomputable section

def report (p : Poset) := Compiler.evaluate (Orientation.erase (discover p))

def conditioned (q : Poset × Word) :=
  counts (reduced Compiler.emitter) (discover q.1,q.2)

def indexWalk (q : Poset × Column × Bool × Word) :=
  walk (reduced Compiler.emitter) (discover q.1,q.2)

def vertices (q : Poset × Word) :=
  optimal (reduced Compiler.emitter) (q.1.code,discover q.1,q.2)

def firstList (p : Poset) := vertices (p,[])

variable (p : Poset)

private theorem bits {k : ℕ} {t : Term (Fin p.code.N) (Fin k)}
    (h : t.Presents true (Covers p.code.rel)) :
    t.Presents true (fun x y => coversB p.code.rel x y = true) :=
  ⟨h.1,h.2.1,fun x y => (h.2.2 x y).trans (coversB_eq_true p.code.rel).symm⟩

theorem conditioned_spec (w : Word) :
    (conditioned (p,w)).map Binary.value = (List.range (p.code.N+1)).map fun j =>
      (PrefixRank.fiber Slots.bit (Slots.atSize (coversB p.code.rel) j)
        (prefixRequest p.code.N w)).card := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  obtain ⟨d,hd⟩ := coversB_labelable (lt := p.code.rel)
  obtain ⟨t,h,_,e,_⟩ := discover_spec p
  dsimp only [conditioned]
  rw [e]
  exact counts_eq Compiler.correct (bits p h) d hd w

private theorem replies {k j : ℕ} {t : Term (Fin p.code.N) (Fin k)}
    {u : Term (Fin p.code.N) (Fin j)} (h : t.Presents true (Covers p.code.rel))
    (g : u.Presents true (Covers p.code.rel)) (c : Column) :
    Slots.Machine.reply t (degree t c) = Slots.Machine.reply u (degree u c) := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  obtain ⟨d,hd⟩ := coversB_labelable (lt := p.code.rel)
  funext w
  dsimp only [Slots.Machine.reply,degree]
  rw [Slots.query_eq (bits p h) d hd,Slots.query_eq (bits p g) d hd,
    Extrema.best_eq h,Extrema.best_eq g]

theorem same_walk (c : Column) (hc : c.2 ≤ p.code.N) (seek : Bool) (arg : Word) :
    indexWalk (p,c,seek,arg) = Orientation.indexWalk (prepare p,c,seek,arg) := by
  obtain ⟨t,h,_,e,_⟩ := discover_spec p
  obtain ⟨u,g,a,_⟩ := prepare_spec p
  dsimp only [indexWalk]
  rw [e,a,walk_eq (P := p) Compiler.correct h c hc seek arg,
    Orientation.walk_correct (P := p) g c hc seek arg,
    replies p h (Orientation.translated (P := p) g).2 c]

theorem same_list (i : Word) :
    vertices (p,i) = Orientation.vertices (prepare p,i) := by
  change Slots.Machine.vertices (p.code,(indexWalk (p,(true,0),true,i)).1) = _
  rw [same_walk p (true,0) (Nat.zero_le _) true i] <;> rfl

theorem vertices_eq (i : Word) :
    vertices (p,i) = Orientation.representative p (Binary.value i) := by
  obtain ⟨u,g,a,_⟩ := prepare_spec p
  rw [same_list,a,Orientation.vertices_eq (P := p) g]

theorem report_spec :
    (report p).1.map Binary.value = (List.range (p.code.N+1)).map (fun j =>
      (Finset.univ.filter fun S => Feasible (coversB p.code.rel) S ∧ cardRel S = j).card) ∧
    (report p).2 = jumpNumber p ∧
    ∃ w ∈ minJumpExts (R := p.code.rel) Finset.univ, firstList p = w.map Fin.val := by
  obtain ⟨t,h,_,e,_⟩ := discover_spec p
  obtain ⟨w,m,v⟩ := (Search.report_spec p).2.2
  refine ⟨?_,?_,w,m,(same_list p []).trans v⟩ <;>
    rw [report,e] <;> dsimp only [Orientation.erase,source] <;> rw [expand_zero]
  · exact (Compiler.evaluate_covers (P := p) h).1
  · exact (Compiler.evaluate_covers (P := p) h).2

end
end HasseJump.Clique.Search.Band
