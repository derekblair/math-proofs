import MathProofs.HasseJump.OrientCorrect
import MathProofs.HasseJump.SlotExpressionTime

/-! # Queries on a supplied undirected expression

The order matrix determines the directions. Only the report erases
leaf names. The other operations use the same numerical slots at all
presentations of the same order.
-/
namespace HasseJump.Clique.Slots.Syntax.Orientation
open HasseTreedepth Param
open Binary (Word)
open Compiler (emitter correct)
open scoped Classical
noncomputable section

abbrev RequestCode := Data × Column × Bool × Word

def erase (q : Source) : ℕ × Tape := (q.1,expand q.1 [] 0 0 q.2.2)

def report (q : Data) := Compiler.evaluate (erase (translate q))

def conditioned (q : Data × Word) := counts (reduced emitter) (translate q.1,q.2)

def indexWalk (q : RequestCode) := walk (reduced emitter) (translate q.1,q.2)

def vertices (q : Data × Word) := optimal (reduced emitter) (q.1.1,translate q.1,q.2)

def firstList (q : Data) := vertices (q,[])

variable {P : Poset} {k : ℕ} {t : Term (Fin P.code.N) (Fin k)}

def input (P : Poset) (t : Term (Fin P.code.N) (Fin k)) : Data := (P.code,k,named t)

theorem translated (h : t.Presents false (und (Covers P.code.rel))) :
    translate (input P t) = source (directed P.code t) ∧
      (directed P.code t).Presents true (Covers P.code.rel) := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  exact ⟨translate_eq (P := P.code) h,directed_covers (P := P.code) h⟩

theorem translated_bits (h : t.Presents false (und (Covers P.code.rel))) :
    (directed P.code t).Presents true (fun x y => coversB P.code.rel x y = true) := by
  have pres := (translated (P := P) h).2
  exact ⟨pres.1,pres.2.1,fun x y => (pres.2.2 x y).trans (coversB_eq_true P.code.rel).symm⟩

theorem report_eq (h : t.Presents false (und (Covers P.code.rel))) :
    let out := report (input P t)
    out.1.map Binary.value = (List.range (P.code.N+1)).map (fun j =>
      (Finset.univ.filter fun S => Feasible (coversB P.code.rel) S ∧ cardRel S = j).card) ∧
    out.2 = jumpNumber P := by
  obtain ⟨eq,pres⟩ := translated (P := P) h
  rw [report,eq]
  dsimp only [erase,source]
  rw [expand_zero]
  exact Compiler.evaluate_covers (P := P) pres

theorem conditioned_eq (h : t.Presents false (und (Covers P.code.rel))) (w : Word) :
    (conditioned (input P t,w)).map Binary.value =
      (List.range (P.code.N+1)).map fun j =>
        (PrefixRank.fiber bit (atSize (coversB P.code.rel) j) (prefixRequest P.code.N w)).card := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  have eq := (translated (P := P) h).1
  obtain ⟨d,hd⟩ := coversB_labelable (lt := P.code.rel)
  have arcs := translated_bits (P := P) h
  dsimp only [conditioned]
  rw [eq]
  exact counts_eq correct arcs d hd w

theorem walk_correct (h : t.Presents false (und (Covers P.code.rel))) (col : Column)
    (hc : col.2 ≤ P.code.N) (seek : Bool) (arg : Word) :
    let u := directed P.code t
    indexWalk (input P t,col,seek,arg) =
      BinaryIndex.run (Machine.reply u (degree u col)) (2*P.code.N) seek arg := by
  obtain ⟨eq,pres⟩ := translated (P := P) h
  dsimp only [indexWalk]
  rw [eq]
  exact walk_eq (P := P) correct pres col hc seek arg

theorem rank_seek (h : t.Presents false (und (Covers P.code.rel))) {j : ℕ}
    (hj : j ≤ P.code.N) {S : Fin P.code.N → Fin P.code.N → Bool}
    (mem : S ∈ atSize (coversB P.code.rel) j) :
    let bits := (questions (List.finRange P.code.N)).map fun q => bit q S
    let i := (indexWalk (input P t,(false,j),false,bits)).2
    Binary.value i < (atSize (coversB P.code.rel) j).card ∧
      Machine.relation P.code.N (Machine.run (P.code,
        (indexWalk (input P t,(false,j),true,i)).1)) = S := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  obtain ⟨eq,pres⟩ := translated (P := P) h
  obtain ⟨d,hd⟩ := coversB_labelable (lt := P.code.rel)
  have arcs := translated_bits (P := P) h
  have back := roundtrip (P := P) correct pres hj mem
  dsimp only at back ⊢
  rw [query_eq arcs d hd j [],PrefixRank.fiber_nil] at back
  simp only [indexWalk,eq]
  exact back

theorem seek_rank (h : t.Presents false (und (Covers P.code.rel))) {j : ℕ}
    (hj : j ≤ P.code.N) (i : Word) (hi : Binary.value i < (atSize (coversB P.code.rel) j).card) :
    let bits := (indexWalk (input P t,(false,j),true,i)).1
    let S := Machine.relation P.code.N (Machine.run (P.code,bits))
    S ∈ atSize (coversB P.code.rel) j ∧
      Binary.value (indexWalk (input P t,(false,j),false,
        (questions (List.finRange P.code.N)).map fun q => bit q S)).2 = Binary.value i := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  obtain ⟨_,pres⟩ := translated (P := P) h
  obtain ⟨d,hd⟩ := coversB_labelable (lt := P.code.rel)
  have arcs := translated_bits (P := P) h
  have valid : Binary.value i < query (directed P.code t) j [] := by
    rw [query_eq arcs d hd,PrefixRank.fiber_nil]
    exact hi
  have inv := (indices (xs := List.finRange P.code.N) (by simp) arcs d hd j).2 _ valid
  dsimp only
  rw [walk_correct (P := P) h (false,j) hj true,walk_correct (P := P) h (false,j) hj false]
  dsimp only [degree,Bool.cond_false]
  rw [Machine.seek_word (p := P) pres,Machine.run_index (p := P) pres,
    Machine.rank_word (p := P) pres]
  exact inv

theorem first_correct (h : t.Presents false (und (Covers P.code.rel))) :
    ∃ w ∈ minJumpExts (R := P.code.rel) Finset.univ, firstList (input P t) = w.map Fin.val := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  obtain ⟨eq,pres⟩ := translated (P := P) h
  obtain ⟨w,hw,out,_⟩ := optimal_correct (P := P) (i := []) correct pres (nonempty_top pres)
  refine ⟨w,hw,?_⟩
  dsimp only [firstList,vertices]
  rw [eq]
  exact out

end
end HasseJump.Clique.Slots.Syntax.Orientation
