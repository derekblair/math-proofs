import MathProofs.HasseJump.OrientQueries

/-! # One optimal list per maximum bump set

Numerical equality of valid indices is equivalent to equality of the
returned lists, even if the presentations or the padding bits differ.
The rank can be read back from the actual bumps of the output.
-/
namespace HasseJump.Clique.Slots.Syntax.Orientation
open HasseTreedepth Param Finset
open Binary (Word)
open scoped Classical
noncomputable section

def optima (P : Poset) :=
  atSize (coversB P.code.rel) (maxBumps (R := P.code.rel) univ)

def completions (P : Poset) (p : Request (Fin P.code.N)) :=
  (PrefixRank.fiber bit (optima P) p).card

def bumpRank (P : Poset) (w : List (Fin P.code.N)) :=
  PrefixRank.rank bit (completions P) (selOf P.code.rel (posUnder w))
    (questions (List.finRange P.code.N)) []

def representative (P : Poset) (i : ℕ) :=
  Machine.vertices (P.code,PrefixRank.unrank (completions P)
    (questions (List.finRange P.code.N)) [] i)

variable {P : Poset} {k : ℕ} {t : Term (Fin P.code.N) (Fin k)}

theorem optimal_counts (h : t.Presents false (und (Covers P.code.rel))) :
    query (directed P.code t) (Extrema.best (directed P.code t)) = completions P := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  obtain ⟨d,hd⟩ := coversB_labelable (lt := P.code.rel)
  funext p
  rw [query_eq (translated_bits (P := P) h) d hd,Extrema.best_eq (translated (P := P) h).2]
  rfl

theorem vertices_eq (h : t.Presents false (und (Covers P.code.rel))) (i : Word) :
    vertices (input P t,i) = representative P (Binary.value i) := by
  have pres := (translated (P := P) h).2
  change Machine.vertices (P.code,(indexWalk (input P t,(true,0),true,i)).1) = _
  rw [walk_correct (P := P) h (true,0) (Nat.zero_le _) true]
  dsimp only [degree,Bool.cond_true]
  rw [Machine.seek_word (p := P) pres,Machine.word,optimal_counts (P := P) h]
  rfl

/-- A maximum required subset leaves no room for an additional bump. -/
theorem exact_bumps {w : List (Fin P.code.N)} {S : Fin P.code.N → Fin P.code.N → Bool}
    (hw : w ∈ exts P.code.rel univ) (sz : cardRel S = maxBumps (R := P.code.rel) univ)
    (sub : ∀ x y, S x y = true → selOf P.code.rel (posUnder w) x y = true) :
    selOf P.code.rel (posUnder w) = S := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  have pos := pos_of_mem_exts hw
  have ok := selOf_feasible (lt := P.code.rel) (pos := posUnder w)
    pos.1.1 pos.1.2.1 pos.1.2.2 pos.2
  have inc : arcsOf S ⊆ arcsOf (selOf P.code.rel (posUnder w)) := by
    rintro ⟨x,y⟩ m
    exact mem_arcsOf.mpr (sub x y (mem_arcsOf.mp m))
  have eq := Finset.eq_of_subset_of_card_le inc ((cardRel_le_maxBumps ok).trans sz.ge)
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [← mem_arcsOf (S := selOf P.code.rel (posUnder w)),← mem_arcsOf (S := S),eq]

theorem vertices_correct (h : t.Presents false (und (Covers P.code.rel))) (i : Word)
    (hi : Binary.value i < (optima P).card) :
    ∃ w ∈ minJumpExts (R := P.code.rel) univ,
      vertices (input P t,i) = w.map Fin.val ∧ bumpRank P w = Binary.value i := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  obtain ⟨eq,pres⟩ := translated (P := P) h
  let u := directed P.code t
  have same : query u (Extrema.best u) = completions P := optimal_counts (P := P) h
  have valid : Binary.value i < query u (Extrema.best u) [] := by
    rw [same,completions,PrefixRank.fiber_nil]
    exact hi
  obtain ⟨w,hw,out,sub⟩ := optimal_correct (P := P) (i := i) Compiler.correct pres valid
  obtain ⟨d,hd⟩ := coversB_labelable (lt := P.code.rel)
  obtain ⟨mem,rank⟩ := (indices (xs := List.finRange P.code.N) (by simp)
    (translated_bits (P := P) h) d hd (Extrema.best u)).2 _ valid
  have sz := (mem_filter.mp mem).2.trans (Extrema.best_eq pres)
  have exactSet := exact_bumps (P := P) (mem_minJumpExts.mp hw).1 sz sub
  refine ⟨w,hw,?_,?_⟩
  · dsimp only [vertices]
    rw [eq]
    exact out
  · rw [bumpRank,exactSet,← same]
    exact rank

def bumpFlags (P : Poset) (w : List (Fin P.code.N)) :=
  (questions (List.finRange P.code.N)).map fun q => bit q (selOf P.code.rel (posUnder w))

theorem rank_actual (h : t.Presents false (und (Covers P.code.rel))) (w : List (Fin P.code.N)) :
    Binary.value (indexWalk (input P t,(true,0),false,bumpFlags P w)).2 = bumpRank P w := by
  have pres := (translated (P := P) h).2
  rw [walk_correct (P := P) h (true,0) (Nat.zero_le _) false]
  dsimp only [degree,Bool.cond_true,bumpFlags]
  rw [Machine.rank_word (p := P) pres,optimal_counts (P := P) h]
  rfl

/-- Unrank with one presentation and rank the output's actual bump
flags with another. The numerical index survives a change of palette. -/
theorem rerank {l : ℕ} {v : Term (Fin P.code.N) (Fin l)}
    (h : t.Presents false (und (Covers P.code.rel)))
    (g : v.Presents false (und (Covers P.code.rel)))
    (i : Word) (hi : Binary.value i < (optima P).card) :
    ∃ w ∈ minJumpExts (R := P.code.rel) univ, vertices (input P t,i) = w.map Fin.val ∧
      Binary.value (indexWalk (input P v,(true,0),false,bumpFlags P w)).2 = Binary.value i := by
  obtain ⟨w,hw,out,r⟩ := vertices_correct (P := P) h i hi
  exact ⟨w,hw,out,(rank_actual (P := P) g w).trans r⟩

theorem same_list {l : ℕ} {v : Term (Fin P.code.N) (Fin l)}
    (h : t.Presents false (und (Covers P.code.rel)))
    (g : v.Presents false (und (Covers P.code.rel)))
    (i j : Word) (hi : Binary.value i < (optima P).card) (hj : Binary.value j < (optima P).card) :
    vertices (input P t,i) = vertices (input P v,j) ↔ Binary.value i = Binary.value j := by
  constructor
  · intro e
    obtain ⟨a,_,ea,ra⟩ := vertices_correct (P := P) h i hi
    obtain ⟨b,_,eb,rb⟩ := vertices_correct (P := P) g j hj
    have lists : a = b := List.map_injective_iff.mpr Fin.val_injective
      (ea.symm.trans (e.trans eb))
    exact ra.symm.trans ((congrArg (bumpRank P) lists).trans rb)
  · intro e
    rw [vertices_eq (P := P) h,vertices_eq (P := P) g,e]

end
end HasseJump.Clique.Slots.Syntax.Orientation
