import MathProofs.HasseJump.CountTargetOrder
import MathProofs.HasseJump.CountTargetFlags

/-! # Signs and witnesses for retained rows

Each numerical target has an exact witness. The one-score invariant
upgrades the lower bound in the witness to equality. At a tip this
turns the signed score comparison into a test on individual arcs.
-/

namespace HasseJump.CountProgram.Targets
open Sheets SignedBags Builder URMTreewidth Finset
open HasseTreedepth Param
open Binary (Word value)

abbrev Key := State × Word
def decodeKey (x : Key) : Row := (x.1,(value x.2 : ℤ))

/-- Numbers of distinct classes are invariant under recoding a projection. -/
def classCount (g : List ℕ) := g.dedup.length

theorem classCount_eq (g : List ℕ) : classCount g = g.toFinset.card := by
  rw [classCount,← List.toFinset_card_of_nodup (List.nodup_dedup g)]
  exact congrArg Finset.card (Finset.ext fun _ => by simp)

private def addClass (l : List ℕ) (x : ℕ) := if x ∈ l then l else x :: l

private theorem scan_classes (l : List ℕ) : l.reverse.foldl addClass [] = l.dedup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,addClass]
    by_cases h : x ∈ l
    · rw [if_pos (List.mem_dedup.mpr h),List.dedup_cons_of_mem h]
    · rw [if_neg (mt List.mem_dedup.mp h),List.dedup_cons_of_notMem h]

theorem pts_classCount {M : CostModel} : PTS M classCount := by
  have step : PTS M fun q : Unit × List ℕ × ℕ => addClass q.2.1 q.2.2 :=
    PTS.ite (Frontier.Transfer.pts_member PTS.snd.fst' PTS.snd.snd').1 PTS.snd.fst'
      (PTS.cons' PTS.snd.snd' PTS.snd.fst')
  have rev : PTS M fun t : List ℕ => t.reverse := Frontier.pts_reverse PTS.ident
  have small (l : List ℕ) : csize (l.foldl addClass []) ≤ csize l := by
    induction l using List.reverseRecOn with
    | nil => exact le_rfl
    | append_singleton l x ih =>
      have h := csize_append l [x]
      rw [csize_cons,csize_nil] at h
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil,addClass]
      split
      · omega
      · rw [csize_cons]; omega
  have scan : PTS M fun l : List ℕ => l.reverse.foldl addClass [] := by
    refine CountWord.pts_fold (fun _ : Unit => addClass) step (PTS.const ())
      (PTS.const ([] : List ℕ)) rev rev.2 ?_
    intro t i _
    refine (small _).trans ?_
    have h := csize_append (t.reverse.take i) (t.reverse.drop i)
    rw [List.take_append_drop,csize_list (t.reverse.drop i)] at h
    omega
  exact PTS.length' (scan.of_eq (g := fun l => l.dedup) fun l => (scan_classes l).symm)

def productTerm (a b : Names) (k : ℕ) : Line :=
  [(bif decide (k % 2 = 0) then a.1 else a.2,b.1)]

theorem productTerm_eq (a b : Names) (k : ℕ) :
    productTerm a b k = term a b (polarity k) := by
  have red : polarity k = (-1 : ℤ)^(k % 2) := by
    calc
      _ = (-1 : ℤ)^(k % 2 + 2 * (k / 2)) := congrArg polarity (Nat.mod_add_div k 2).symm
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  have h : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases h with e|e <;> norm_num [productTerm,term,red,e]

theorem pts_productTerm {M : CostModel} :
    PTS M fun q : Names × Names × ℕ => productTerm q.1 q.2.1 q.2.2 := by
  have pos : PTS M fun q : Names × Names × ℕ => decide (q.2.2 % 2 = 0) :=
    PTS.eq' (PTS.snd.snd'.mod (PTS.const 2)) (PTS.const 0)
  exact PTS.cons' ((PTS.cond' pos PTS.fst.fst' PTS.fst.snd').pair PTS.snd.fst'.fst')
    (PTS.const [])

section Witness
variable {V : Type} [DecidableEq V] [Fintype V] {v : Weight V} {E : Arcs V}
  {s : Frontier.Schedule V} {r : Row}

/-- The row score equals the clipped weight of an actual selection. -/
theorem exact_target (ok : Correct (SignedDecisions.clip v) E s.root
    (s.eval (SignedDecisions.clip v) E)) (mem : r ∈ layout v s E) :
    ∃ S f, Real E S f ∧ r.1 = stateOf S s.root f ∧
      r.2 = (selectionWeight (SignedDecisions.clip v) S : ℤ) := by
  obtain ⟨⟨t,n⟩,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_targetList.mp mem))
  obtain ⟨S,f,real,lo,eq⟩ := ok.real _ m
  change t = stateOf S s.root f at eq
  obtain ⟨k,h,hi⟩ := ok.cover S f real
  rw [← eq] at h
  have same := single_eval (SignedDecisions.clip v) s E t n k m h
  exact ⟨S,f,real,eq,congrArg (fun a : ℕ => (a : ℤ)) (le_antisymm lo (hi.trans_eq same.symm))⟩

omit [Fintype V] in
theorem seed_code {b : List V} (nd : b.Nodup) {f : V → ℕ} (code : r.1.g = codeL b f) :
    codeL b (rank (Guarded.readOrder b r)) = r.1.g ∧
    charge (Guarded.readOrder b r) = polarity (classCount r.1.g) := by
  have c := (compressed b.toFinset f).code (l := b) (Subset.refl _)
  have eq := Guarded.readOrder_eq b r nd (compress b.toFinset f) (c.symm.trans code.symm)
  rw [eq,charge,levels,classCount_eq,code,classes b f nd]
  exact ⟨c.symm,rfl⟩

omit [DecidableEq V] in
theorem unclipped_iff (v : Weight V) (S : Arcs V) :
    SignedDecisions.score v S = (selectionWeight (SignedDecisions.clip v) S : ℤ) ↔
      ∀ e ∈ arcsOf S, 0 ≤ v e := by
  rw [SignedDecisions.score,selectionWeight,Nat.cast_sum,
    sum_eq_sum_iff_of_le (fun e _ => show v e ≤ (SignedDecisions.clip v e : ℤ) by
      unfold SignedDecisions.clip; omega)]
  exact forall_congr' fun e => forall_congr' fun _ => by
    unfold SignedDecisions.clip
    omega

end Witness
end HasseJump.CountProgram.Targets
