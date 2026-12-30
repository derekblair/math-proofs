import MathProofs.HasseJump.CountingPairRestricted
import MathProofs.HasseJump.CountingPairTotals

/-! # Transporting a retained list to the restricted decision problem

Every retained question already satisfies the promise, so erasing
the proofs restores exactly the old list. There is no extra charge
on the generator or the decoder.
-/

namespace HasseJump.CountingPosition.Paired
open HasseTreedepth Param Flat

noncomputable def certified (qs : List Question) := (bank qs).map guardAt

theorem erase_certified (qs : List Question) :
    (certified qs).map Subtype.val = bank qs := by
  rw [certified,List.map_map]
  calc
    _ = (bank qs).map id := by
      refine List.map_congr_left fun q h => ?_
      have ok : relevant q = true := decide_eq_true (bank_mem h).2
      change (guardAt q).val = q
      rw [guardAt,dif_pos ok]
    _ = _ := List.map_id _

theorem certified_code (qs : List Question) : enc (certified qs) = enc (bank qs) := by
  rw [← erase_certified qs,enc_list,enc_list,List.map_map] <;> rfl

theorem certified_answers (qs : List Question) :
    (certified qs).map restricted.answer = (bank qs).map target.answer := by
  rw [← erase_certified qs]
  refine Eq.trans ?_ (List.map_map (l := certified qs) (f := fun v : Valid => v.val)
    (g := fun q : Question => target.answer q)).symm
  exact List.map_congr_left fun q _ => Bool.eq_iff_iff.mpr
    ((restricted.answer_eq_true q).trans (target.answer_eq_true q.val).symm)

end HasseJump.CountingPosition.Paired

namespace HasseJump.WeightedCNF.CallTable
open HasseTreedepth Param CountingPosition.Flat CountingPosition.Paired

theorem restricted_positions {M : CostModel} {P : Problem} {qs : P.base.I → List target.I}
    (r : CallTable M P target qs) :
    WordTable M P restricted (fun x => certified (qs x)) := by
  obtain ⟨⟨_,run,time⟩,⟨a,d,written⟩,⟨b,param⟩,⟨f,e,sz⟩,read,u,ok,finish,cost⟩ :=
    r.distinct_positions
  have mem (x : P.base.I) (q : Valid) (h : q ∈ certified (qs x)) : q.val ∈ bank (qs x) := by
    erw [← erase_certified]
    exact List.mem_map.mpr ⟨q,h,rfl⟩
  refine ⟨⟨_,M.recode run (fun x => certified_code (qs x)),time⟩,⟨a,d,?_⟩,
    ⟨b,fun x q h => param x q.val (mem x q h)⟩,⟨f,e,?_⟩,read,u,?_,finish,cost⟩
  · intro x
    exact (congrArg BTree.size (certified_code (qs x))).le.trans (written x)
  · intro x q h
    have le : restricted.size q ≤ target.size q.val := Nat.le_add_right _ _
    exact le.trans (sz x q.val (mem x q h))
  · intro x
    dsimp only
    erw [certified_answers]
    exact ok x

end HasseJump.WeightedCNF.CallTable
