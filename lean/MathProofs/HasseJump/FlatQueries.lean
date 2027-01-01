import MathProofs.HasseJump.FlatCost
import MathProofs.HasseJump.OrientRepresentatives

/-! # Queries after reversing individual links

Compare the binary walk on every valid column with the four-bank
translation. The index argument itself can be arbitrary.
-/

namespace HasseJump.Clique.Flat
open HasseTreedepth Param Slots.Syntax
open Slots.Syntax.Orientation (Data input RequestCode)
open Binary (Word)
open scoped Classical
noncomputable section

def report (q : Data) := Compiler.evaluate (Orientation.erase (translate q))

def conditioned (q : Data × Word) := counts (reduced Compiler.emitter) (translate q.1,q.2)

def indexWalk (q : RequestCode) := walk (reduced Compiler.emitter) (translate q.1,q.2)

def vertices (q : Data × Word) :=
  optimal (reduced Compiler.emitter) (q.1.1,translate q.1,q.2)

def firstList (q : Data) := vertices (q,[])

variable {p : Poset} {k : ℕ} {t : Term (Fin p.code.N) (Fin k)}
  (h : p.code.height ≤ 2) (ht : t.Presents false (und (Covers p.code.rel)))

private theorem bits {u : Term (Fin p.code.N) (Fin k)}
    (hu : u.Presents true (Covers p.code.rel)) :
    u.Presents true (fun x y => coversB p.code.rel x y = true) :=
  ⟨hu.1,hu.2.1,fun x y => (hu.2.2 x y).trans (coversB_eq_true p.code.rel).symm⟩

include h ht

theorem conditioned_eq (w : Word) :
    (conditioned (input p t,w)).map Binary.value = (List.range (p.code.N+1)).map fun j =>
      (PrefixRank.fiber Slots.bit (Slots.atSize (coversB p.code.rel) j)
        (prefixRequest p.code.N w)).card := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  obtain ⟨d,hd⟩ := coversB_labelable (lt := p.code.rel)
  obtain ⟨eq,pres,_⟩ := translated h ht
  dsimp only [conditioned]
  rw [eq]
  exact counts_eq Compiler.correct (bits (p := p) pres) d hd w

theorem same_walk (c : Column) (hc : c.2 ≤ p.code.N) (seek : Bool) (arg : Word) :
    indexWalk (input p t,c,seek,arg) = Orientation.indexWalk (input p t,c,seek,arg) := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  obtain ⟨d,hd⟩ := coversB_labelable (lt := p.code.rel)
  obtain ⟨eq,pres,_⟩ := translated h ht
  let u := direct (Covers p.code.rel) t
  let v := Orientation.directed p.code t
  have same : Slots.Machine.reply u (degree u c) = Slots.Machine.reply v (degree v c) := by
    funext w
    dsimp only [Slots.Machine.reply,degree,u,v]
    rw [Slots.query_eq (bits (p := p) pres) d hd,
      Slots.query_eq (Orientation.translated_bits (P := p) ht) d hd,Extrema.best_eq pres,
      Extrema.best_eq (Orientation.translated (P := p) ht).2]
  dsimp only [indexWalk]
  rw [eq,walk_eq (P := p) Compiler.correct pres c hc seek arg,
    Orientation.walk_correct (P := p) ht c hc seek arg,same]

theorem same_list (i : Word) :
    vertices (input p t,i) = Orientation.vertices (input p t,i) := by
  change Slots.Machine.vertices (p.code,(indexWalk (input p t,(true,0),true,i)).1) = _
  rw [same_walk h ht (true,0) (Nat.zero_le _) true i] <;> rfl

theorem vertices_eq (i : Word) :
    vertices (input p t,i) = Orientation.representative p (Binary.value i) :=
  (same_list h ht i).trans (Orientation.vertices_eq (P := p) ht i)

theorem report_spec :
    (report (input p t)).1.map Binary.value = (List.range (p.code.N+1)).map (fun j =>
      (Finset.univ.filter fun S => Feasible (coversB p.code.rel) S ∧ cardRel S = j).card) ∧
    (report (input p t)).2 = jumpNumber p ∧
    ∃ w ∈ minJumpExts (R := p.code.rel) Finset.univ, firstList (input p t) = w.map Fin.val := by
  obtain ⟨eq,pres,_⟩ := translated h ht
  obtain ⟨w,m,v⟩ := Orientation.first_correct (P := p) ht
  refine ⟨?_,?_,w,m,(same_list h ht []).trans v⟩ <;>
    rw [report,eq] <;> dsimp only [Orientation.erase,source] <;> rw [expand_zero]
  · exact (Compiler.evaluate_covers (P := p) pres).1
  · exact (Compiler.evaluate_covers (P := p) pres).2

end
end HasseJump.Clique.Flat
