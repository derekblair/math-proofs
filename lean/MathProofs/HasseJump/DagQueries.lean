import MathProofs.HasseJump.DagTranslation
import MathProofs.HasseJump.OrientRepresentatives

/-! # Counting, indexing and realizing on the path order

The caller supplies no order matrix. Both the translator and the list
decoder use the matrix computed from the original named expression.
-/
namespace HasseJump.Clique.Slots.Syntax.Shortcut
open HasseTreedepth Param Finset
open Binary (Word)
open Compiler (emitter correct)
open scoped Classical
noncomputable section

def report (q : Source) := Compiler.evaluate (Orientation.erase (translate q))

def conditioned (q : Input) := counts (reduced emitter) (translate q.1,q.2)

def indexWalk (q : Query) := walk (reduced emitter) (translate q.1,q.2)

def vertices (q : Input) := optimal (reduced emitter) (matrix q.1,translate q.1,q.2)

def firstList (q : Source) := vertices (q,[])

variable {n k : ℕ} {t : Term (Fin n) (Fin k)}

theorem translated_bits (h : Valid t) :
    (reducedTerm t).Presents true (fun x y => coversB (order h).code.rel x y = true) := by
  have pres := translated h
  exact ⟨pres.1,pres.2.1,fun x y => (pres.2.2 x y).trans (coversB_eq_true (order h).code.rel).symm⟩

theorem report_eq (h : Valid t) :
    let out := report (source t)
    out.1.map Binary.value = (List.range (n+1)).map (fun j =>
      (univ.filter fun S => Feasible (coversB (order h).code.rel) S ∧ cardRel S = j).card) ∧
    out.2 = jumpNumber (order h) := by
  rw [report,translate_eq h]
  dsimp only [Orientation.erase,source]
  erw [expand_zero (reducedTerm t)]
  exact Compiler.evaluate_covers (P := order h) (translated h)

theorem conditioned_eq (h : Valid t) (w : Word) :
    (conditioned (source t,w)).map Binary.value = (List.range (n+1)).map fun j =>
      (PrefixRank.fiber bit (atSize (coversB (order h).code.rel) j) (prefixRequest n w)).card := by
  have : IsStrictOrder _ (order h).code.rel := (order h).isPoset
  obtain ⟨d,hd⟩ := coversB_labelable (lt := (order h).code.rel)
  dsimp only [conditioned]
  rw [translate_eq h]
  exact counts_eq correct (translated_bits h) d hd w

theorem walk_correct (h : Valid t) (c : Column) (hc : c.2 ≤ n) (seek : Bool) (arg : Word) :
    indexWalk (source t,c,seek,arg) =
      BinaryIndex.run (Machine.reply (reducedTerm t) (degree (reducedTerm t) c))
        (2*(order h).code.N) seek arg := by
  dsimp only [indexWalk]
  rw [translate_eq h]
  exact walk_eq (P := order h) correct (translated h) c hc seek arg

theorem size_count (h : Valid t) (j : ℕ) (a : Request (Fin n)) :
    query (reducedTerm t) j a =
      (PrefixRank.fiber bit (atSize (coversB (order h).code.rel) j) a).card := by
  have : IsStrictOrder _ (order h).code.rel := (order h).isPoset
  obtain ⟨d,hd⟩ := coversB_labelable (lt := (order h).code.rel)
  exact query_eq (translated_bits h) d hd j a

theorem rank_seek (h : Valid t) {j : ℕ} (hj : j ≤ n) {S : Fin n → Fin n → Bool}
    (mem : S ∈ atSize (coversB (order h).code.rel) j) :
    let bs := (questions (List.finRange n)).map fun q => bit q S
    let i := (indexWalk (source t,(false,j),false,bs)).2
    Binary.value i < (atSize (coversB (order h).code.rel) j).card ∧
      Machine.relation n (Machine.run (matrix (source t),
        (indexWalk (source t,(false,j),true,i)).1)) = S := by
  have back := roundtrip (P := order h) correct (translated h) hj mem
  dsimp only at back ⊢
  erw [size_count h,PrefixRank.fiber_nil] at back
  simp only [indexWalk,translate_eq h]
  exact back

theorem seek_rank (h : Valid t) {j : ℕ} (hj : j ≤ n) (i : Word)
    (hi : Binary.value i < (atSize (coversB (order h).code.rel) j).card) :
    let bs := (indexWalk (source t,(false,j),true,i)).1
    let S := Machine.relation (order h).code.N (Machine.run ((order h).code,bs))
    S ∈ atSize (coversB (order h).code.rel) j ∧
      Binary.value (indexWalk (source t,(false,j),false,
        (questions (List.finRange (order h).code.N)).map fun q => bit q S)).2 = Binary.value i := by
  have : IsStrictOrder _ (order h).code.rel := (order h).isPoset
  obtain ⟨d,hd⟩ := coversB_labelable (lt := (order h).code.rel)
  have inside : Binary.value i < query (reducedTerm t) j [] := by
    erw [size_count h,PrefixRank.fiber_nil]
    exact hi
  have back := (indices (xs := List.finRange n) (by simp)
    (translated_bits h) d hd j).2 _ inside
  dsimp only
  rw [walk_correct h (false,j) hj true,walk_correct h (false,j) hj false]
  dsimp only [degree,Bool.cond_false]
  erw [Machine.seek_word (p := order h) (translated h),
    Machine.run_index (p := order h) (translated h),Machine.rank_word (p := order h) (translated h)]
  exact back

theorem optimal_counts (h : Valid t) :
    query (reducedTerm t) (Extrema.best (reducedTerm t)) = Orientation.completions (order h) := by
  have : IsStrictOrder _ (order h).code.rel := (order h).isPoset
  funext p
  erw [size_count h,Extrema.best_eq (V := Fin (order h).code.N)
    (lt := (order h).code.rel) (translated h)] <;> rfl

theorem vertices_correct (h : Valid t) (i : Word)
    (hi : Binary.value i < (Orientation.optima (order h)).card) :
    ∃ w ∈ minJumpExts (R := (order h).code.rel) univ,
      vertices (source t,i) = w.map Fin.val ∧ Orientation.bumpRank (order h) w = Binary.value i := by
  have : IsStrictOrder _ (order h).code.rel := (order h).isPoset
  have pres := translated h
  have same := optimal_counts h
  have valid : Binary.value i < query (reducedTerm t) (Extrema.best (reducedTerm t)) [] := by
    erw [same,Orientation.completions,PrefixRank.fiber_nil]
    exact hi
  obtain ⟨w,hw,out,sub⟩ := optimal_correct (P := order h) (i := i) correct pres valid
  obtain ⟨d,hd⟩ := coversB_labelable (lt := (order h).code.rel)
  obtain ⟨mem,rank⟩ := (indices (xs := List.finRange n) (by simp)
    (translated_bits h) d hd (Extrema.best (reducedTerm t))).2 _ valid
  have sz := (mem_filter.mp mem).2.trans
    (Extrema.best_eq (V := Fin (order h).code.N) (lt := (order h).code.rel) pres)
  have exactSet := Orientation.exact_bumps (P := order h) (mem_minJumpExts.mp hw).1 sz sub
  refine ⟨w,hw,?_,?_⟩
  · dsimp only [vertices]
    rw [translate_eq h]
    exact out
  · erw [Orientation.bumpRank,exactSet,← same]
    exact rank

theorem first_correct (h : Valid t) :
    ∃ w ∈ minJumpExts (R := (order h).code.rel) univ, firstList (source t) = w.map Fin.val := by
  have : IsStrictOrder _ (order h).code.rel := (order h).isPoset
  obtain ⟨w,hw,out,_⟩ := optimal_correct (P := order h) (i := []) correct
    (translated h) (nonempty_top (translated h))
  refine ⟨w,hw,?_⟩
  dsimp only [firstList,vertices]
  rw [translate_eq h]
  exact out

end
end HasseJump.Clique.Slots.Syntax.Shortcut
