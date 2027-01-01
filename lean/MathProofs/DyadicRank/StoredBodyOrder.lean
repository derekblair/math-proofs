import MathProofs.DyadicRank.StoredBodyFactor

/-! The compiler visits rows in numerical order. The grouped
specification uses last occurrences in the word. Only the product
over whole blocks is reordered. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredWalk
variable {p n : ℕ}

theorem reorder (f : Site p n → Jet) (t : Pair n) {xs ys : Blocks p}
    (h : xs.Perm ys) :
    eval Jet.op (load f) (term xs t) = eval Jet.op (load f) (term ys t) := by
  unfold term
  induction h with
  | nil => rfl
  | cons b _ ih => rw [chain,chain,eval,eval,ih]
  | swap b c bs =>
    simp only [chain,eval,Jet.op,Jet.times,Prod.mk.injEq]
    constructor <;> ring
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

def activeBlocks (u : List ℕ) (is : List (Fin p)) :=
  (is.filter (fun i => decide (i.val < opened u))).map (fun i => fiber p u i.val)

theorem blocks_perm {u : List ℕ} (hu : u ∈ partitions p) :
    (activeBlocks u (List.finRange p)).Perm (StoredWalk.decode p u) := by
  obtain ⟨hl,hr⟩ := (mem_partitions p u).mp hu
  have hb := (opened_le hr).trans_eq hl
  let xs := (List.finRange p).filter (fun i => decide (i.val < opened u))
  have hn : (xs.map Fin.val).Nodup :=
    ((List.nodup_finRange p).filter _).map Fin.val_injective
  have he : (xs.map Fin.val).Perm (List.range (opened u)) := by
    refine (List.perm_ext_iff_of_nodup hn List.nodup_range).mpr ?_
    intro k
    simp only [xs,List.mem_range,List.mem_map,List.mem_filter,List.mem_finRange,
      true_and,decide_eq_true_eq]
    exact ⟨by rintro ⟨i,hi,rfl⟩; exact hi,fun h => ⟨⟨k,h.trans_le hb⟩,h,rfl⟩⟩
  simpa only [activeBlocks,xs,List.map_map,Function.comp_def,StoredWalk.decode] using
    (he.trans (names_perm hu)).map (fiber p u)

variable (q : ℕ) (z : Pattern.Weight p n) (j : Pattern.Role p × Fin n)
  (a : Fin n) {u : List ℕ}

theorem rows_eval (hu : u.length = p) (t : Pair n) (is : List (Fin p)) :
    eval combineJet (markedLoad q z j a u)
      (chain true (factor a t.2.2) (endpoints t) is) =
      castJet q (eval Jet.op (load (mark z j)) (term (activeBlocks u is) t)) := by
  unfold activeBlocks term
  induction is with
  | nil => exact ends_eval q z j a u t
  | cons i is ih =>
    rw [chain,eval,ih,List.filter_cons]
    by_cases hi : i.val < opened u
    · rw [ite_eq_left (decide_eq_true hi),List.map_cons,chain,eval,
        factor_open q z j a hu i hi,cast_op]
    · rw [ite_eq_right (by simp [hi]),factor_shut q z j a i (Nat.le_of_not_lt hi),cast_op]
      simp [Jet.op,Jet.times,Jet.one]

theorem piece_eval (hu : u ∈ partitions p) (t : Pair n) :
    eval combineJet (markedLoad q z j a u) (piece p a t) =
      castJet q (Jet.sum (Jet.prod (mark z j)) (assignments t (StoredWalk.decode p u))) := by
  rw [piece,rows_eval q z j a ((mem_partitions _ _).mp hu).1,
    reorder _ t (blocks_perm hu),term_eval]

theorem formula_eval (hu : u ∈ partitions p) (N : Graph n) :
    eval combineJet (markedLoad q z j a u) (formula p N a) =
      castJet q (Jet.sum (Jet.prod (mark z j)) (StoredWalk.words N (StoredWalk.decode p u))) := by
  unfold formula StoredWalk.words
  rw [Jet.sum_flat]
  induction work N with
  | nil => rw [chain,eval,markedLoad,load_copy a u _ _ (by omega),ite_eq_left (by omega),Jet.sum]
  | cons t ts ih =>
    rw [chain,eval,piece_eval q z j a hu,ih,cast_op,Jet.sum]
    rfl

end DyadicRank.StoredBody
