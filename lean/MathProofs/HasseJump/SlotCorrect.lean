import MathProofs.HasseJump.SlotMachine
import MathProofs.HasseJump.SlotWitness

/-! # Reading the numerical decoder at each pair of vertices -/

namespace HasseJump.Clique.Slots.Machine
open HasseTreedepth Param PrefixRank

def relation (n : ℕ) (w : List Bool) (x y : Fin n) := cell n w x.val y.val

variable {n : ℕ}

theorem relation_square (f : ℕ → ℕ → Bool) (x y : Fin n) :
    relation n (square n f) x y = f x.val y.val := by
  have h := Binary.product_cell (List.range n) (List.range n) (fun e => f e.1 e.2)
    x.val y.val (by simp) (by simp)
  rw [List.getElem_range,List.getElem_range,List.length_range] at h
  exact h

private theorem all_indices (p : ℕ → Bool) :
    (List.range n).all p = true ↔ ∀ i : Fin n, p i.val = true := by
  rw [List.all_eq_true]
  exact ⟨fun h i => h _ (List.mem_range.mpr i.isLt),
    fun h i hi => h ⟨i,List.mem_range.mp hi⟩⟩

private theorem impliesB_true (a b : Bool) :
    impliesB a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

private theorem forced_true (w : List Bool) (u y : Fin n) :
    forced n w u.val y.val = true ↔
      relation n w u y = true ∧ (∀ v, relation n w u v = true → v = y) := by
  rw [forced,Bool.and_eq_true,all_indices]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h v hv
    exact Fin.ext (of_decide_eq_true ((impliesB_true _ _).mp (h v) hv))
  · intro h v
    exact (impliesB_true _ _).mpr fun hv => decide_eq_true (congrArg Fin.val (h v hv))

theorem relation_advance (n : ℕ) (w : List Bool) :
    relation n (advance n w) = claimColumns (relation n w) := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [advance,relation_square,claimColumns,Bool.and_eq_true,Bool.and_eq_true,
    all_indices,decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h u hu onlyY
    have reserved := (forced_true w u y).mpr ⟨hu,onlyY⟩
    exact Fin.ext (of_decide_eq_true ((impliesB_true _ _).mp (h u) reserved))
  · intro h u
    apply (impliesB_true _ _).mpr
    intro reserved
    obtain ⟨hu,onlyY⟩ := (forced_true w u y).mp reserved
    exact decide_eq_true (congrArg Fin.val (h u hu onlyY))

private theorem passes (l : List ℕ) (w : List Bool) :
    relation n (l.foldl (fun b _ => advance n b) w) = prune l.length (relation n w) := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons,ih,relation_advance,List.length_cons,prune]

private theorem offset {V : Type} [BEq V] [LawfulBEq V] (x : V) (b : Bool)
    (xs : List V) (hx : x ∈ xs) :
    (questions xs).idxOf (x,b) = xs.idxOf x * 2 + b.toNat := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    have front : questions (a :: xs) = (a,false) :: (a,true) :: questions xs := rfl
    rw [front]
    by_cases h : a = x
    · subst a
      cases b <;> simp
    · have ne (c : Bool) : (a,c) ≠ (x,b) := fun e => h (congrArg Prod.fst e)
      have mem := (List.mem_cons.mp hx).resolve_left (Ne.symm h)
      rw [List.idxOf_cons_ne _ (ne false),List.idxOf_cons_ne _ (ne true),
        List.idxOf_cons_ne _ h,ih mem]
      omega

-- Use the same equality instances as the polymorphic definition of recover.
private theorem question_at {V : Type} [DecidableEq V] (xs : List V) (nd : xs.Nodup)
    (i : ℕ) (hi : i < xs.length) (b : Bool) :
    (questions xs).idxOf (xs[i],b) = i * 2 + b.toNat := by
  rw [offset _ b xs (List.getElem_mem hi),nd.idxOf_getElem _ hi]

theorem question_index (x : Fin n) (b : Bool) :
    (questions (List.finRange n)).idxOf (x,b) = x.val * 2 + b.toNat := by
  have idx : (List.finRange n).idxOf x = x.val := by
    have h : x.val < (List.finRange n).length := by simp
    have g : (List.finRange n)[x.val] = x := by rw [List.getElem_finRange]
    simpa only [g] using (List.nodup_finRange n).idxOf_getElem _ h
  rw [offset x b (List.finRange n) (by simp),idx]

/-- Equality with the abstract decoder does not need a promise on the word. -/
theorem run_eq (p : PosetCode) (bs : List Bool) :
    relation p.N (run (p,bs)) = recover (coversB p.rel) (List.finRange p.N) bs := by
  change relation p.N ((List.range p.N).foldl (fun w _ => advance p.N w) (seed (p,bs))) = _
  rw [passes,List.length_range,recover,decode,Fintype.card_fin]
  apply congrArg (prune (V := Fin p.N) p.N)
  funext x y
  have atSlot (v : Fin p.N) (b : Bool) :=
    question_at (List.finRange p.N) (List.nodup_finRange _) v.val (by simp) b
  have outBit := atSlot x true
  have inBit := atSlot y false
  rw [List.getElem_finRange,Bool.toNat_true] at outBit
  rw [List.getElem_finRange,Bool.toNat_false,Nat.add_zero] at inBit
  dsimp only [seed]
  rw [relation_square,entry_coverRows p x y,outBit,inBit]

theorem run_flags (p : PosetCode) {S : Fin p.N → Fin p.N → Bool}
    (ok : Feasible (coversB p.rel) S) :
    relation p.N (run (p,(questions (List.finRange p.N)).map fun q => bit q S)) = S := by
  rw [run_eq]
  exact recover_eq (by simp) ok

theorem vertices_eq (p : PosetCode) (bs : List Bool) :
    vertices (p,bs) = (Refinement.realize (List.finRange p.N)
      (fun x y => decide (p.rel x y)) (coversB p.rel)
      (relation p.N (run (p,bs)))).map Fin.val := by
  have hv : (List.finRange p.N).map Fin.val = List.range p.N := by
    apply List.ext_getElem <;> simp
  have ord (i j : Fin p.N) : entry (rowsOf p.lt) i j = decide (p.rel i j) := by
    rw [entry_rowsOf p i.isLt j.isLt]
    exact Bool.eq_iff_iff.mpr decide_eq_true_iff.symm
  change Refinement.finish p (run (p,bs)) = _
  rw [Refinement.finish,← hv,Binary.map_realize Fin.val Fin.val_injective]
  simp only [ord,entry_coverRows]
  rfl

/-- Extra bumps are allowed when the subset is smaller than the maximum. -/
theorem realize_flags (p : Poset) {S : Fin p.code.N → Fin p.code.N → Bool}
    (ok : Feasible (coversB p.code.rel) S) :
    ∃ w ∈ exts p.code.rel Finset.univ,
      vertices (p.code,(questions (List.finRange p.code.N)).map fun q => bit q S) = w.map Fin.val ∧
      ∀ x y, S x y = true → selOf p.code.rel (posUnder w) x y = true := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  obtain ⟨hw,adj⟩ := Refinement.realize_correct (List.finRange p.code.N)
    (List.nodup_finRange _) (by simp) ok
  exact ⟨_,hw,by rw [vertices_eq,run_flags p.code ok],adj⟩

variable {K : Type} [DecidableEq K] {p : Poset} {t : Term (Fin p.code.N) K}

noncomputable def word (t : Term (Fin n) K) (j i : ℕ) :=
  unrank (query t j) (questions (List.finRange n)) [] i

theorem word_length (t : Term (Fin n) K) (j i : ℕ) : (word t j i).length = 2*n := by
  rw [word,unrank_length,questions_length,List.length_finRange]

/-- The whole size class, and hence any prefix of it, fits the same bit bound. -/
theorem query_bound (h : t.Presents true (Covers p.code.rel)) (j : ℕ)
    (a : Request (Fin p.code.N)) : query t j a ≤ 2^(2*p.code.N) := by
  classical
  have : IsStrictOrder _ p.code.rel := p.isPoset
  obtain ⟨d,hd⟩ := coversB_labelable (lt := p.code.rel)
  have pres : t.Presents true (fun x y => coversB p.code.rel x y = true) :=
    ⟨h.1,h.2.1,fun x y => (h.2.2 x y).trans (coversB_eq_true p.code.rel).symm⟩
  rw [query_eq pres d hd]
  let s := fiber bit (atSize (coversB p.code.rel) j) a
  have ok : ∀ T ∈ s, Feasible (coversB p.code.rel) T :=
    fun _ hT => (Finset.mem_filter.mp (Finset.mem_filter.mp ((mem_fiber bit _).mp hT).1).1).2
  simpa only [Fintype.card_fin] using family_bound s ok

private theorem edge_eq (h : t.Presents true (Covers p.code.rel)) :
    t.edgeBit true = coversB p.code.rel := by
  funext x y
  exact Bool.eq_iff_iff.mpr (((Term.edgeBit_iff t true x y).trans (h.2.2 x y)).trans
    (coversB_eq_true p.code.rel).symm)

theorem run_index (h : t.Presents true (Covers p.code.rel)) (j i : ℕ) :
    relation p.code.N (run (p.code,word t j i)) =
      subsetAt (List.finRange p.code.N) t j i := by
  rw [run_eq,word,subsetAt,edge_eq h]

theorem vertices_index (h : t.Presents true (Covers p.code.rel))
    {i : ℕ} (hi : i < query t (Extrema.best t) []) :
    ∃ w ∈ minJumpExts (R := p.code.rel) Finset.univ,
      vertices (p.code,word t (Extrema.best t) i) = w.map Fin.val ∧
      ∀ x y, subsetAt (List.finRange p.code.N) t (Extrema.best t) i x y = true →
        selOf p.code.rel (posUnder w) x y = true := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  obtain ⟨hw,adj⟩ := listAt_correct (List.nodup_finRange _) (by simp) h hi
  refine ⟨_,hw,?_,adj⟩
  rw [vertices_eq,run_index h,listAt,edge_eq h]

end HasseJump.Clique.Slots.Machine
