import MathProofs.HasseJump.CountingPairKeys
import MathProofs.HasseJump.CertificateCost

/-! # Restoring the original Boolean vector with one extra zero

Address zero reads a fixed false bit. Positive addresses are
one-based indices in the retained list. The plan and its charge
depend only on the original questions.
-/

namespace HasseJump.CountingPosition.Paired
open HasseTreedepth Param Flat

def location (xs : List Question) (q : Question) :=
  bif relevant q then (xs.map key).idxOf (key q) + 1 else 0

def plan (qs : List Question) := qs.map (location (bank qs))

def scatter (z : List Bool × List ℕ) :=
  z.2.map fun i => (false :: z.1).getD i false

theorem bank_hit {qs : List Question} {q : Question}
    (m : q ∈ qs) (h : relevant q = true) : key q ∈ (bank qs).map key := by
  rw [bank_keys,List.mem_dedup]
  exact List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨m,h⟩,rfl⟩

theorem location_le {qs : List Question} {q : Question} (m : q ∈ qs) :
    location (bank qs) q ≤ (bank qs).length := by
  unfold location
  cases h : relevant q with
  | false => exact Nat.zero_le _
  | true =>
    have lt := List.idxOf_lt_length_iff.mpr (bank_hit m h)
    rw [List.length_map] at lt
    exact lt

theorem scatter_correct (qs : List Question) :
    scatter ((bank qs).map target.answer,plan qs) = qs.map target.answer := by
  change ((qs.map (location (bank qs))).map fun i =>
    (false :: (bank qs).map target.answer).getD i false) = qs.map target.answer
  rw [List.map_map]
  refine List.map_congr_left fun q m => ?_
  change (false :: (bank qs).map target.answer).getD (location (bank qs) q) false =
    target.answer q
  rw [location]
  cases h : relevant q with
  | false =>
    exact (irrelevant q (by simp [h])).symm
  | true =>
    rw [Bool.cond_true,List.getD_cons_succ]
    have hit := bank_hit m h
    have lt := List.idxOf_lt_length_iff.mpr hit
    have eq := List.getElem_idxOf lt
    rw [List.getElem_map] at eq
    have short : ((bank qs).map key).idxOf (key q) < ((bank qs).map target.answer).length := by
      erw [List.length_map]
      rw [List.length_map] at lt
      exact lt
    erw [List.getD_eq_getElem _ _ short,List.getElem_map]
    exact answer_eq eq

theorem plan_size (qs : List Question) :
    csize (plan qs) ≤ qs.length * ((bank qs).length + 2) + 1 := by
  have le := sum_map_le_of_mem (l := qs) (v := fun q => csize (location (bank qs) q))
    (B := (bank qs).length + 1) (fun q h => Nat.succ_le_succ (location_le h))
  rw [plan,csize_list,List.length_map,List.map_map]
  rw [show (bank qs).length + 2 = ((bank qs).length + 1) + 1 by rfl,
    Nat.mul_succ qs.length ((bank qs).length + 1)]
  exact Nat.succ_le_succ (Nat.add_le_add_right le _)

private theorem address_eq (xs : List Question) (q : Question) :
    (xs.map fun p => (same (key p) (key q)).toNat).idxOf 1 =
      (xs.map key).idxOf (key q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons]
    by_cases t : key x = key q
    · rw [(same_iff _ _).mpr t,t,Bool.toNat_true,List.idxOf_cons_self,List.idxOf_cons_self]
    · rw [Bool.eq_false_iff.mpr (mt (same_iff _ _).mp t),Bool.toNat_false,
        List.idxOf_cons_ne _ (show (0 : ℕ) ≠ 1 by decide),List.idxOf_cons_ne _ t,ih]

theorem pts_plan {M : CostModel} : PTS M plan := by
  have flag : PTS M fun z : (List Question × Question) × Question =>
      same (key z.2) (key z.1.2) :=
    ((PTS.snd.comp pts_key).pair (PTS.fst.snd'.comp pts_key)).comp pts_same
  have num : PTS M Bool.toNat := PTS.ident.recode fun _ => rfl
  have addr : PTS M fun z : List Question × Question =>
      ((bank z.1).map key).idxOf (key z.2) := by
    have row := PTS.map₂ (F := fun (z : List Question × Question) p =>
      (same (key p) (key z.2)).toNat) (pts_up pts_bank) (flag.comp num)
    exact (Certificate.pts_idx row (PTS.const 1)).of_eq fun z => (address_eq (bank z.1) z.2).symm
  exact PTS.map₂ (F := fun qs => location (bank qs)) PTS.ident
    (PTS.cond' (PTS.snd.comp pts_relevant) (addr.add (PTS.const 1)) (PTS.const 0))

end HasseJump.CountingPosition.Paired
