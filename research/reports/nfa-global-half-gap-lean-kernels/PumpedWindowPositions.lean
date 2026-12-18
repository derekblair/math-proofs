import ExtractedWindowPieces

open scoped BigOperators
namespace PumpedWindowPositions
open ExtractedWindowPieces WeightedBlockWords LiteralPathTransport LiteralWordRuns
variable {Alphabet Q : Type*}

def literalCuts (offset : ℕ) : List (List Alphabet) → List (ℕ×ℕ)
  | gap::b::rs =>
      let start := offset+gap.length
      let stop := start+b.length
      (start,stop)::literalCuts stop rs
  | _ => []

/-- The starts and stops computed from a piece decomposition are exactly
the states tested by allCross. The final suffix is never counted. -/
theorem allCross_iff_positions (R : Q → Q → Prop) (run : ℕ→Q) (offset : ℕ)
    (xs : List (List Alphabet)) :
    allCross R (observedSeams xs (fun i => run (offset+i.val))) ↔
      ∀ p ∈ literalCuts offset xs, ¬R (run p.2) (run p.1) := by
  induction xs using List.twoStepInduction generalizing offset with
  | nil => simp [observedSeams,allCross,literalCuts]
  | singleton g => simp [observedSeams,allCross,literalCuts]
  | cons_cons g b rs ih =>
      simp only [observedSeams,allCross,literalCuts,splitState,leftPos,Fin.val_last,
        Function.comp_apply,rightPos,List.mem_cons]
      have he :
          ((fun i : Fin ((g::b::rs).flatten.length+1) => run (offset+i.val)) ∘
            rightPos g (b::rs).flatten) ∘ rightPos b rs.flatten =
          (fun i => run (offset+g.length+b.length+i.val)) := by
        funext i
        change run (offset+(g.length+(b.length+i.val)))=_
        simp only [Nat.add_assoc]
      have hf := congrArg (observedSeams rs) he
      have hg : offset+(g.length+b.length)=offset+g.length+b.length := by omega
      rw [hg]
      constructor
      · rintro ⟨h1,h2⟩ p (hp|hp)
        · rw [hp]
          exact h1
        · have h2' : allCross R (observedSeams rs (fun i=>run (offset+g.length+b.length+i.val))) :=
            (congrArg (allCross R) hf) ▸ h2
          exact (ih _).mp h2' p hp
      · intro h
        refine ⟨h _ (Or.inl rfl),?_⟩
        have h2 := (ih _).mpr (fun p hp => h p (Or.inr hp))
        exact (congrArg (allCross R) hf).symm ▸ h2

/-- Absolute intervals of every pumped block carrying a true mark. The
offset moves past the actual block and actual separating word after every
entry. -/
def flaggedCuts (b v : List Alphabet) (offset : ℕ) :
    List (ℕ×Bool) → List (ℕ×ℕ)
  | [] => []
  | (x,f)::xs =>
    let stop := offset+(block b x).length
    let rest := flaggedCuts b v (stop+v.length) xs
    if f then (offset,stop)::rest else rest

theorem flagged_skip (b v : List Alphabet) (a : ℕ) (xs : List ℕ)
    (ys : List (ℕ×Bool)) :
    flaggedCuts b v a (unmarked xs++ys) =
      flaggedCuts b v (a+(front b v xs).length) ys := by
  induction xs generalizing a with
  | nil => simp [unmarked,front]
  | cons n xs ih =>
    simp only [unmarked,List.map_cons,List.cons_append,flaggedCuts,Bool.false_eq_true,
      ite_false,front,List.flatMap_cons,List.length_append]
    have h := ih (a+(block b n).length+v.length)
    unfold unmarked front at h
    rw [h]
    congr 1
    omega

theorem front_back_len (b v : List Alphabet) (xs : List ℕ) :
    (front b v xs).length=(back b v xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold front back at ih ⊢
    simp only [List.flatMap_cons,List.length_append,ih]
    omega

private theorem flagged_rest (b v r : List Alphabet) (a : ℕ)
    (rs : List (List ℕ×ℕ)) (aft : List ℕ) :
    flaggedCuts b v (a+v.length)
       (rs.flatMap (fun q => unmarked q.1 ++ [(q.2,true)]) ++ unmarked aft) =
    literalCuts a (rs.flatMap (fun q => [back b v q.1 ++ v,block b q.2]) ++ [back b v aft ++ r]) := by
  induction rs generalizing a with
  | nil =>
    simp only [List.flatMap_nil,List.nil_append,literalCuts]
    have h := flagged_skip b v (a+v.length) aft []
    simpa [flaggedCuts] using h
  | cons q rs ih =>
    simp only [List.flatMap_cons,List.append_assoc,List.cons_append,List.nil_append]
    rw [flagged_skip,front_back_len]
    simp only [flaggedCuts, literalCuts,List.length_append,ite_true]
    have hp : a+v.length+(back b v q.1).length =
        a+((back b v q.1).length+v.length) := by omega
    rw [hp]
    rw [ih]

theorem MarkedPiecesCuts (m : Marking) (l b v r : List Alphabet) :
    flaggedCuts b v l.length m.annotated = literalCuts 0 (m.pieces l b v r) := by
  simp only [Marking.annotated, Marking.pieces]
  rw [flagged_skip]
  simp only [flaggedCuts,literalCuts,List.length_append, Nat.zero_add,ite_true]
  rw [flagged_rest b v r]

theorem pumped_cross_positions (R : Q → Q → Prop) (run : ℕ→Q)
    (l b v r : List Alphabet) (m : Marking) :
    allCross R (observedSeams (m.pieces l b v r) (fun i => run i.val)) ↔
    ∀ p ∈ flaggedCuts b v l.length m.annotated, ¬R (run p.2) (run p.1) := by
  simpa only [Nat.zero_add,MarkedPiecesCuts m l b v r] using
    allCross_iff_positions R run 0 (m.pieces l b v r)

theorem pumped_cross_run (R : Q → Q → Prop) (A : Alphabet → Matrix Q Q ℕ)
    (l b v r : List Alphabet) (m : Marking) (s t : Q)
    (p : ValidStates A (m.pieces l b v r).flatten s t) :
    allCross R (observedSeams (m.pieces l b v r) p.val) ↔
    ∀ z ∈ flaggedCuts b v l.length m.annotated,
      ¬R (stateNat A s t p z.2) (stateNat A s t p z.1) := by
  have he : (fun i : Fin ((m.pieces l b v r).flatten.length+1) =>
      stateNat A s t p i.val)=p.val := by
    funext i
    have hi : i.val ≤ (m.pieces l b v r).flatten.length := by omega
    simp only [stateNat,Nat.min_eq_left hi]
  simpa only [he] using pumped_cross_positions R (stateNat A s t p) l b v r m

/-- The geometrical interval for the i-th block, before specifying any
subset of marked positions. -/
def blockCut (b v : List Alphabet) (a : ℕ) (xs : List ℕ)
    (i : Fin xs.length) : ℕ×ℕ :=
  let start := a+(front b v (xs.take i.val)).length
  (start,start+(block b (xs.get i)).length)

theorem flagged_index_mem (b v : List Alphabet) (a : ℕ) (xs : List ℕ)
    (mark : Fin xs.length → Bool) (z : ℕ×ℕ) :
    z ∈ flaggedCuts b v a (List.ofFn fun i => (xs.get i,mark i)) ↔
      ∃ i : Fin xs.length, mark i = true ∧ z=blockCut b v a xs i := by
  induction xs generalizing a with
  | nil => simp [flaggedCuts]
  | cons x xs ih =>
    rw [List.ofFn_succ]
    have h0 : blockCut b v a (x::xs) 0 = (a,a+(block b x).length) := by
      simp [blockCut,front]
    have hs (i : Fin xs.length) :
        blockCut b v a (x::xs) i.succ =
        blockCut b v (a+(block b x).length+v.length) xs i := by
      unfold blockCut
      have he : (x::xs).get i.succ=xs.get i := rfl
      simp only [Fin.val_succ,List.take_succ_cons,front,List.flatMap_cons,List.length_append]
      rw [he]
      congr 1 <;> omega
    simp only [List.get_cons_zero,flaggedCuts]
    change (z ∈ if mark (0 : Fin (xs.length+1)) = true then
      (a,a+(block b x).length)::flaggedCuts b v (a+(block b x).length+v.length)
        (List.ofFn fun i : Fin xs.length => (xs.get i,mark i.succ))
      else flaggedCuts b v (a+(block b x).length+v.length)
        (List.ofFn fun i : Fin xs.length => (xs.get i,mark i.succ))) ↔
      ∃ i : Fin (xs.length+1), mark i=true ∧ z=blockCut b v a (x::xs) i
    rw [Fin.exists_fin_succ]
    have hk := ih (a+(block b x).length+v.length) (fun i => mark i.succ)
    by_cases hm : mark 0 = true
    · simp only [hm,ite_true,List.mem_cons,h0,hs,true_and]
      exact or_congr_right hk
    · simp only [hm,Bool.false_eq_true,ite_false,false_and,false_or,hs]
      exact hk

theorem marked_count (xs : List ℕ) (mark : Fin xs.length → Bool) :
    ((List.ofFn fun i => (xs.get i,mark i)).filter Prod.snd).length =
      (Finset.univ.filter fun i => mark i=true).card := by
  rw [Finset.card_filter]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.ofFn_succ]
    have htail := ih (fun i => mark i.succ)
    change ((List.cons (x,mark 0) (List.ofFn fun i : Fin xs.length =>
      (xs.get i,mark i.succ))).filter Prod.snd).length =
      ∑ i : Fin (xs.length+1), if mark i=true then 1 else 0
    rw [Fin.sum_univ_succ]
    by_cases h0 : mark 0=true
    · simp only [List.filter_cons,h0,ite_true,List.length_cons]
      omega
    · simp only [List.filter_cons,h0,Bool.false_eq_true,ite_false,zero_add]
      exact htail

/-- Every nonempty chosen set of pumped block indices is realized by a
grouped marking with precisely these physical window intervals. -/
theorem marking_for_indices (b v : List Alphabet) (a : ℕ) (xs : List ℕ)
    (mark : Fin xs.length → Bool) (h : ∃ i, mark i=true) :
    ∃ m : Marking, m.profile=xs ∧
      m.rest.length+1=(Finset.univ.filter fun i => mark i=true).card ∧ ∀ z,
      z ∈ flaggedCuts b v a m.annotated ↔
        ∃ i : Fin xs.length, mark i=true ∧ z=blockCut b v a xs i := by
  let P := List.ofFn fun i : Fin xs.length => (xs.get i,mark i)
  obtain ⟨i,hi⟩ := h
  have hp : ∃ k, (k,true)∈P := by
    refine ⟨xs.get i,(List.mem_ofFn' _ _).2 ⟨i,?_⟩⟩
    simp [hi]
  obtain ⟨m,hm⟩ := Marking.of_annotated P hp
  have hf : P.map Prod.fst=xs := by
    unfold P
    rw [List.map_ofFn]
    exact List.ofFn_get xs
  refine ⟨m,m.annotated_profile.symm.trans ((congrArg (List.map Prod.fst) hm).trans hf),?_,?_⟩
  · rw [← m.annotated_num_marked,hm]
    exact marked_count xs mark
  · intro z
    rw [hm]
    exact flagged_index_mem b v a xs mark z

#print axioms marked_count
#print axioms marking_for_indices
#print axioms flagged_index_mem
#print axioms pumped_cross_run
#print axioms MarkedPiecesCuts
#print axioms pumped_cross_positions
end PumpedWindowPositions
