import MathProofs.HasseJump.CountingPairWidth
import MathProofs.HasseJump.CountDistinct

/-! # One digit question per numbered order and position

Ignore the supplied deletion list and jump value when comparing
questions. Retain a whole promised input from the original list at
the last occurrence of each relevant key.
-/

namespace HasseJump.CountingPosition.Paired
open HasseTreedepth Param Flat CountProgram

abbrev Key := (ℕ × List (List Bool)) × ℕ

def key (q : Question) : Key := (q.1.val.val.1.code.toData,q.2)

def sameRows (x y : List (List Bool)) :=
  decide (x.length = y.length) &&
    (List.range x.length).all fun i => eqB (x.getD i []) (y.getD i [])

theorem sameRows_iff (x y : List (List Bool)) : sameRows x y = true ↔ x = y := by
  rw [sameRows,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨len,test⟩
    refine List.ext_getElem len fun i hi hj => ?_
    have h := (eqB_iff _ _).mp (test i (List.mem_range.mpr hi))
    rwa [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at h
  · rintro rfl
    exact ⟨rfl,fun _ _ => (eqB_iff _ _).mpr rfl⟩

def same (x y : Key) :=
  (decide (x.1.1 = y.1.1) && sameRows x.1.2 y.1.2) && decide (x.2 = y.2)

theorem same_iff (x y : Key) : same x y = true ↔ x = y := by
  simp only [same,Bool.and_eq_true,decide_eq_true_eq,sameRows_iff,Prod.ext_iff]

theorem answer_eq {p q : Question} (eq : key p = key q) :
    target.answer p = target.answer q := by
  have ord : p.1.val.val.1.code = q.1.val.val.1.code :=
    PosetCode.toData_injective (congrArg Prod.fst eq)
  have index : p.2 = q.2 := congrArg (fun k : Key => k.2) eq
  apply Bool.eq_iff_iff.mpr
  refine (target.answer_eq_true p).trans (Iff.trans ?_ (target.answer_eq_true q).symm)
  change digit 2 (minJumpCountCode p.1.val.val.1.code) p.2 = 1 ↔
    digit 2 (minJumpCountCode q.1.val.val.1.code) q.2 = 1
  rw [ord,index]

def bank (qs : List Question) :=
  Distinct.keep (fun p q => same (key p) (key q)) (qs.filter relevant)

theorem bank_keys (qs : List Question) :
    (bank qs).map key = ((qs.filter relevant).map key).dedup :=
  Distinct.decode (fun p q => same (key p) (key q)) key (fun _ _ => same_iff _ _)
    (qs.filter relevant)

theorem bank_nodup (qs : List Question) : ((bank qs).map key).Nodup := by
  rw [bank_keys]
  exact List.nodup_dedup _

theorem bank_mem {qs : List Question} {q : Question} (h : q ∈ bank qs) :
    q ∈ qs ∧ q.2 < span (AnchorOrder.fours.size q.1 / 2) := by
  have m := Distinct.subset (fun p q => same (key p) (key q)) (qs.filter relevant) q h
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  exact ⟨a,of_decide_eq_true b⟩

variable {M : CostModel}

theorem pts_key : PTS M key := by
  have raw : PTS M fun q : Question => q.1.val.val := PTS.fst.recode fun _ => rfl
  have p : PTS M fun q : Question => q.1.val.val.1.code.toData :=
    raw.fst'.recode fun _ => rfl
  exact p.pair PTS.snd

theorem pts_same : PTS M fun z : Key × Key => same z.1 z.2 := by
  have x : PTS M fun z : Key × Key => z.1.1.2 := PTS.fst.fst'.snd'
  have y : PTS M fun z : Key × Key => z.2.1.2 := PTS.snd.fst'.snd'
  have row : PTS M fun z : (Key × Key) × ℕ =>
      eqB (z.1.1.1.2.getD z.2 []) (z.1.2.1.2.getD z.2 []) :=
    pts_eqB (PTS.getD' (pts_up x) PTS.snd []) (PTS.getD' (pts_up y) PTS.snd [])
  have rows : PTS M fun z : Key × Key => sameRows z.1.1.2 z.2.1.2 :=
    (PTS.eq' x.length' y.length').and' (pts_allB x.length'.range' row)
  exact ((PTS.eq' PTS.fst.fst'.fst' PTS.snd.fst'.fst').and' rows).and'
    (PTS.eq' PTS.fst.snd' PTS.snd.snd')

theorem pts_bank : PTS M bank := by
  have select : PTS M fun qs : List Question => qs.filter relevant :=
    PTS.filter₂ (P := fun _ => relevant) PTS.ident (PTS.snd.comp pts_relevant)
  have test : PTS M fun z : Question × Question => same (key z.1) (key z.2) :=
    ((PTS.fst.comp pts_key).pair (PTS.snd.comp pts_key)).comp pts_same
  exact select.comp (Distinct.pts_keep (fun p q => same (key p) (key q)) test)

end HasseJump.CountingPosition.Paired
