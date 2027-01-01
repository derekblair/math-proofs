import MathProofs.HasseJump.CountingPairPlan

/-! # Cost of retrieving answers and retaining original questions

The supplied Boolean list can be empty, short or arbitrarily long.
No primitive computes its length. One constant-time pairing adds
the algebraic zero at the head before indexing.
-/

namespace HasseJump.CountingPosition.Paired
open HasseTreedepth Param Flat CountProgram

private theorem kept {A : Type} (cmp : A → A → Bool) (xs : List A) :
    (Distinct.keep cmp xs).Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.refl []
  | cons x xs ih =>
    rw [Distinct.keep,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change (bif (Distinct.keep cmp xs).any (cmp x) then Distinct.keep cmp xs
      else x :: Distinct.keep cmp xs).Sublist (x :: xs)
    cases (Distinct.keep cmp xs).any (cmp x) with
    | false => exact List.Sublist.cons_cons x ih
    | true => exact List.Sublist.cons x ih

theorem bank_sublist (qs : List Question) : (bank qs).Sublist qs :=
  (kept (fun p q => same (key p) (key q)) (qs.filter relevant)).trans List.filter_sublist

theorem bank_size (qs : List Question) : csize (bank qs) ≤ csize qs := by
  have sub := bank_sublist qs
  rw [csize_list,csize_list]
  exact Nat.succ_le_succ (Nat.add_le_add
    ((sub.map csize).sum_le_sum (fun _ _ => Nat.zero_le _)) sub.length_le)

theorem bank_clip (qs : List Question) : bank (qs.map clip) = bank qs := by
  have filter : (qs.map clip).filter relevant = qs.filter relevant := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      by_cases h : q.2 ≤ limit q.1
      · have eq : clip q = q := by rw [clip,min_eq_left h]
        rw [List.map_cons,eq,List.filter_cons,List.filter_cons,ih]
      · have miss : relevant q = false :=
          Bool.eq_false_iff.mpr fun yes => h (relevant_limit q yes).le
        have large : limit (clip q).1 ≤ (clip q).2 := by
          change limit q.1 ≤ min q.2 (limit q.1)
          exact le_min (le_of_not_ge h) le_rfl
        have skip : relevant (clip q) = false :=
          Bool.eq_false_iff.mpr fun yes => (not_lt_of_ge large) (relevant_limit _ yes)
        simp only [List.map_cons,List.filter_cons,skip,miss,Bool.false_eq_true,ite_false,ih]
  rw [bank,bank,filter]

theorem scatter_time {M : CostModel} :
    ∃ t, M.Runs scatter t ∧ PolyIn t (fun z => csize z.2) := by
  obtain ⟨c,e,read⟩ := M.getD false
  obtain ⟨a,zero⟩ := M.const (α := List Bool × List ℕ) false
  obtain ⟨b,first⟩ := M.fst (α := List Bool) (β := List ℕ)
  obtain ⟨d,last⟩ := M.snd (α := List Bool) (β := List ℕ)
  have padHead := M.recode (g := fun z : List Bool × List ℕ => false :: z.1)
    (M.pair zero first) (fun _ => rfl)
  have len : PolyIn (fun z : List Bool × List ℕ => z.2.length) (fun z => csize z.2) :=
    PolyIn.self.mono fun z => length_le_csize z.2
  have each : PolyIn (fun z : List Bool × List ℕ => c * (csize z.2+1)^e)
      (fun z => csize z.2) := ⟨c,e,fun _ => le_rfl⟩
  have bound := (PolyIn.const (a+b+d)).add (((len.mul each).add len).add (PolyIn.const 1))
  have run := M.comp (M.pair padHead last) (M.map read)
  refine ⟨_,run,bound.mono fun z => ?_⟩
  apply Nat.add_le_add_left
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  refine sum_map_le_of_mem (l := z.2) (v := fun i => c * (i+1)^e) fun i hi => ?_
  have le : i+1 ≤ csize z.2 := csize_le_of_mem hi
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le.trans (Nat.le_succ _)) _)

end HasseJump.CountingPosition.Paired
