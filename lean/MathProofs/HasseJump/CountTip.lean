import MathProofs.HasseJump.CountSeed

/-! # Tip instructions from the routed bits of a numerical target

The three tests at a position are permission to omit, permission to
select, and agreement with clipping. Only a routed tie can fail the
third test. An empty sum still gets two writes.
-/

namespace HasseJump.CountProgram.Targets
open Sheets Builder Guarded SignedBags HasseTreedepth Param
open Binary (Word pairs decisions indices value weight)
open Frontier.Transport (idx)
open Finset

abbrev Check := (Bool × Bool) × Bool

def probes (n : ℕ) (bits : Word) :=
  (List.range bits.length).map fun j => ((decisions n).getD j (0,0),bits.getD j false)

def nonneg (w : Weights) (e : ℕ × ℕ) :=
  !(entry w.1 e.1 e.2) || numericEq (weight w.2 e) []

def inspect (w : Weights) (b g : List ℕ) (q : (ℕ × ℕ) × Bool) : Check :=
  let t := q.2 && decide (g.getD (b.idxOf q.1.1) 0 = g.getD (b.idxOf q.1.2) 0)
  ((!t,!q.2 || t),!t || nonneg w q.1)

def leafLine (n : ℕ) (w : Weights) (bits : Word) (b : List ℕ) (x : Key) : RowLine :=
  let l := (probes n bits).map (inspect w b x.1.g)
  let k := classCount x.1.g + (l.filter fun u => !u.1.1).length
  bif l.all Prod.snd then Guarded.mark (l.map Prod.fst) (productTerm (1,0) (1,0) k) else []

section
variable {n : ℕ} (w : Weights) (E : Arcs (Fin n)) (b : List (Fin n))

theorem probes_eq :
    probes n ((pairs n).map fun e => E e.1 e.2) =
      (pairs n).map fun e => (indices e,E e.1 e.2) := by
  have d : decisions n = (pairs n).map indices := by
    rw [Binary.decisions,← numbered n]
    exact Frontier.Transport.pairs (number n) _
  apply List.ext_getElem
  · simp only [probes,List.length_map,List.length_range]
  intro j hj _
  have lt : j < (pairs n).length := by
    simpa only [probes,List.length_map,List.length_range] using hj
  simp only [probes,d,List.getElem_map,List.getElem_range,
    getD_of_lt (0,0) (show j < ((pairs n).map indices).length by simpa using lt),
    getD_of_lt false (show j < ((pairs n).map fun e => E e.1 e.2).length by simpa using lt)]

theorem nonneg_eq (e : Fin n × Fin n) :
    nonneg w (indices e) = true ↔ 0 ≤ signed n w e := by
  simp only [nonneg,Bool.or_eq_true,Bool.not_eq_true',numericEq_iff,Binary.value,signed,Binary.indices]
  cases entry w.1 e.1.val e.2.val with
  | false => simp
  | true =>
    rw [Bool.cond_true]
    simp only [Bool.true_eq_false,false_or]
    omega

private theorem omit_bit (p t : Bool) :
    (!decide (p = true → (p && t) = false)) = (p && t) := by
  cases p <;> cases t <;> decide

private theorem permissions_bits (p t : Bool) :
    (!(p && t),!p || (p && t)) =
      (decide (p = true → (p && t) = false),decide (p = true → (p && t) = true)) := by
  cases p <;> cases t <;> decide

private theorem inspect_eq (nd : b.Nodup) (sub : endsOf E ⊆ b.toFinset)
    (f : Fin n → ℕ) (e : Fin n × Fin n) :
    inspect w (b.map (number n)) (codeL b f) (indices e,E e.1 e.2) =
      ((decide (E e.1 e.2 = true → tied E f e.1 e.2 = false),
        decide (E e.1 e.2 = true → tied E f e.1 e.2 = true)),
        decide (tied E f e.1 e.2 = true → 0 ≤ signed n w e)) := by
  have test : (E e.1 e.2 && decide
      ((codeL b f).getD ((b.map (number n)).idxOf (indices e).1) 0 =
       (codeL b f).getD ((b.map (number n)).idxOf (indices e).2) 0)) = tied E f e.1 e.2 := by
    change (E e.1 e.2 && decide
      ((codeL b f).getD ((b.map (number n)).idxOf (number n e.1)) 0 =
       (codeL b f).getD ((b.map (number n)).idxOf (number n e.2)) 0)) = _
    rw [idx,idx,tied]
    cases a : E e.1 e.2 with
    | false => rfl
    | true =>
      obtain ⟨l,r⟩ := arcsOf_true a
      rw [Bool.true_and,Bool.true_and,decide_eq_decide]
      exact (codeL_mono b f nd (List.mem_toFinset.mp (sub l)) (List.mem_toFinset.mp (sub r))).2
  simp only [inspect,test]
  refine Prod.ext ?_ (Bool.eq_iff_iff.mpr ?_)
  · exact permissions_bits (E e.1 e.2) (decide (f e.1 = f e.2))
  · simp only [Bool.or_eq_true,Bool.not_eq_true',nonneg_eq,decide_eq_true_eq]
    cases tied E f e.1 e.2 <;> simp

private theorem selected_count (S : Arcs (Fin n)) :
    ((pairs n).filter fun e => S e.1 e.2).length = cardRel S := by
  have nd : (pairs n).Nodup := (List.nodup_finRange n).product (List.nodup_finRange n)
  rw [← List.toFinset_card_of_nodup (nd.filter _),cardRel]
  apply congrArg Finset.card
  ext e
  rcases e with ⟨x,y⟩
  rw [List.mem_toFinset,List.mem_filter,mem_arcsOf]
  have all : (x,y) ∈ pairs n := List.mem_product.mpr ⟨by simp,by simp⟩
  exact ⟨fun h => h.2,fun h => ⟨all,h⟩⟩

private theorem line_eq (nd : b.Nodup) (sub : endsOf E ⊆ b.toFinset)
    (x : Key) (f : Fin n → ℕ) (code : x.1.g = codeL b f) :
    leafLine n w ((pairs n).map fun e => E e.1 e.2) (b.map (number n)) x =
      if SignedDecisions.score (signed n w) (tied E f) =
          (selectionWeight (SignedDecisions.clip (signed n w)) (tied E f) : ℤ) then
        Guarded.mark (localMask (pairs n) E f) (term (1,0) (1,0)
          (polarity (classCount x.1.g) * polarity (cardRel (tied E f))))
      else [] := by
  let test := fun e : Fin n × Fin n =>
    inspect w (b.map (number n)) x.1.g (indices e,E e.1 e.2)
  let l := (pairs n).map test
  have perm : l.map Prod.fst = localMask (pairs n) E f := by
    simp only [l,test,List.map_map,Function.comp_def,code,inspect_eq w E b nd sub f,
      localMask,mask]
  have card : (l.filter fun u => !u.1.1).length = cardRel (tied E f) := by
    have eq : (fun e => !(test e).1.1) = fun e => tied E f e.1 e.2 := by
      funext e
      simp only [test,code,inspect_eq w E b nd sub f]
      exact omit_bit (E e.1 e.2) (decide (f e.1 = f e.2))
    unfold l
    rw [List.filter_map,List.length_map]
    change ((pairs n).filter fun e => !(test e).1.1).length = _
    rw [eq,selected_count]
  have ok : l.all Prod.snd = true ↔
      SignedDecisions.score (signed n w) (tied E f) =
        (selectionWeight (SignedDecisions.clip (signed n w)) (tied E f) : ℤ) := by
    rw [unclipped_iff]
    simp only [l,List.all_eq_true,List.forall_mem_map,test,code,inspect_eq w E b nd sub f,
      decide_eq_true_eq]
    constructor
    · rintro h ⟨u,v⟩ m
      exact h (u,v) (List.mem_product.mpr ⟨by simp,by simp⟩) (mem_arcsOf.mp m)
    · exact fun h e _ t => h e (mem_arcsOf.mpr t)
  have raw : (probes n ((pairs n).map fun e => E e.1 e.2)).map
      (inspect w (b.map (number n)) x.1.g) = l := by
    simp only [probes_eq,List.map_map,Function.comp_def,l,test]
  simp only [leafLine,raw,Bool.cond_eq_ite]
  exact if_congr ok (by rw [perm,card,productTerm_eq,polarity_add]) rfl

theorem leafLine_eq (nd : b.Nodup) (sub : endsOf E ⊆ b.toFinset)
    (ok : Correct (SignedDecisions.clip (signed n w)) E b
      ((Frontier.Schedule.tip b).eval (SignedDecisions.clip (signed n w)) E))
    (x : Key) (mem : decodeKey x ∈ layout (signed n w) (.tip b) E) :
    leafLine n w ((pairs n).map fun e => E e.1 e.2) (b.map (number n)) x =
      tip (pairs n) (signed n w) b E (decodeKey x) := by
  let r := decodeKey x
  let a := readOrder b r
  obtain ⟨S,f,real,state,level⟩ := exact_target (s := .tip b) ok mem
  change r.1 = stateOf S b f at state
  have code : r.1.g = codeL b f := congrArg State.g state
  obtain ⟨c,sg⟩ := seed_code nd code
  have same := same_of_code nd (c.trans code)
  have tie : tied E (rank a) = S := (tied_local sub same).trans (tied_eq real)
  have valid : Legal (fun _ _ => True) E (rank a) := by
    apply (legal_local sub same _).mpr
    apply (legal_iff _).mpr
    rw [tied_eq real]
    exact ⟨real,fun _ _ _ => trivial⟩
  have st : stateOf (tied E (rank a)) b (rank a) = r.1 := by
    rw [tie,state]
    exact congrArg (fun g => (⟨g,inBits S b,outBits S b⟩ : State)) (c.trans code)
  have matchScore :
      (stateOf (tied E (rank a)) b (rank a),SignedDecisions.score (signed n w) (tied E (rank a))) = r ↔
      SignedDecisions.score (signed n w) (tied E (rank a)) =
        (selectionWeight (SignedDecisions.clip (signed n w)) (tied E (rank a)) : ℤ) := by
    rw [tie] at st ⊢
    exact ⟨fun h => (congrArg Prod.snd h).trans level,fun h => Prod.ext st (h.trans level.symm)⟩
  rw [line_eq w E b nd sub x (rank a) c.symm,tip_single b (decodeKey x) (signed n w) nd]
  have val : Legal (fun _ _ => True) E (rank (readOrder b (decodeKey x))) := valid
  simp only [tipAt,ite_eq_left val,selectTerm]
  by_cases eq : SignedDecisions.score (signed n w) (tied E (rank a)) =
      (selectionWeight (SignedDecisions.clip (signed n w)) (tied E (rank a)) : ℤ)
  · rw [ite_eq_left eq,ite_eq_left (matchScore.mpr eq),sg]
    rfl
  · rw [ite_eq_right eq,ite_eq_right (mt matchScore.mp eq)]
    rfl

end
end HasseJump.CountProgram.Targets
