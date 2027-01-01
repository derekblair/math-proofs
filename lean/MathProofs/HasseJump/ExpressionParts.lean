import MathProofs.HasseJump.BagBlocksKeys
import MathProofs.HasseJump.ExpressionProfileSearch

/-! # Local orders on Hasse components

A component contains every intermediate element of each of its strict
comparisons. Consequently the local search sees exactly the induced
Hasse graph, in either interpretation. Empty indices are allowed.
-/

namespace HasseJump.Clique.Search.Parts
open HasseTreedepth Param Frontier.Exact.Blocks
open Profiles (target width original_spec trim)

variable (p : Poset) (i : ℕ)

theorem read_mem (x : Fin (members p i).length) :
    (members p i).getD x.val 0 ∈ members p i := by
  rw [List.getD_eq_getElem _ _ x.isLt]
  exact List.getElem_mem x.isLt

def name (x : Fin (members p i).length) : Fin p.code.N :=
  ⟨(members p i).getD x.val 0,List.mem_range.mp (List.mem_filter.mp (read_mem p i x)).1⟩

def part : Poset where
  code := ⟨(members p i).length,fun x y => p.code.lt (name p i x) (name p i y)⟩
  isPoset := by
    show IsStrictOrder _ (fun x y => p.code.rel (name p i x) (name p i y))
    have : IsStrictOrder _ p.code.rel := p.isPoset
    exact { irrefl := fun x => irrefl_of p.code.rel (name p i x)
            trans := fun _ _ _ h g => trans_of p.code.rel h g }

theorem size_le : (part p i).code.N ≤ p.code.N := by
  change (members p i).length ≤ _
  unfold members
  exact (List.length_filter_le _ _).trans_eq List.length_range

theorem inj : Function.Injective (name p i) := by
  intro x y e
  have eq : (members p i).getD x.val 0 = (members p i).getD y.val 0 := congrArg Fin.val e
  have nd : (members p i).Nodup := List.nodup_range.filter _
  rw [List.getD_eq_getElem _ _ x.isLt,List.getD_eq_getElem _ _ y.isLt] at eq
  exact Fin.ext (nd.getElem_inj_iff.mp eq)

theorem name_label (x : Fin (part p i).code.N) : label p (name p i x).val = i :=
  of_decide_eq_true (List.mem_filter.mp (read_mem p i x)).2

theorem locate (x : Fin p.code.N) (h : label p x.val = i) : ∃ a, name p i a = x := by
  have mem : x.val ∈ members p i :=
    List.mem_filter.mpr ⟨List.mem_range.mpr x.isLt,decide_eq_true h⟩
  have lt := idxOf_lt_length mem
  refine ⟨⟨_,lt⟩,Fin.ext ?_⟩
  change (members p i).getD ((members p i).idxOf x.val) 0 = x.val
  rw [List.getD_eq_getElem _ _ lt,List.getElem_idxOf lt]

theorem label_rel {x y : Fin p.code.N} (h : p.code.rel x y) :
    label p x.val = label p y.val := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  have chain := transGen_covers h
  clear h
  induction chain with
  | single e => exact label_edge p (Or.inl e)
  | tail _ e ih => exact ih.trans (label_edge p (Or.inl e))

theorem covers (x y : Fin (part p i).code.N) :
    Covers (part p i).code.rel x y ↔ Covers p.code.rel (name p i x) (name p i y) := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e,fun z l r => ?_⟩
    obtain ⟨a,rfl⟩ := locate p i z ((label_rel p l).symm.trans (name_label p i x))
    exact h a l r
  · exact fun h => ⟨h.1,fun z => h.2 (name p i z)⟩

variable (d : Bool)

theorem target_iff (x y : Fin (part p i).code.N) :
    target d (part p i) x y ↔ target d p (name p i x) (name p i y) := by
  cases d with
  | true => exact covers p i x y
  | false => exact or_congr (covers p i x y) (covers p i y x)

theorem label_target {x y : Fin p.code.N} (e : target d p x y) :
    label p x.val = label p y.val := by
  cases d with
  | true => exact label_edge p (Or.inl e)
  | false => exact label_edge p e

private theorem colour {n k : ℕ} (t : Term (Fin n) (Fin k)) : 0 < k := by
  induction t with
  | empty j => exact Nat.zero_lt_of_lt j.isLt
  | leaf _ j => exact Nat.zero_lt_of_lt j.isLt
  | fork _ _ ih _ => exact ih
  | paint _ _ _ ih => exact ih
  | link _ _ _ ih => exact ih

theorem width_pos : 0 < width d p := by
  obtain ⟨t,_⟩ := (original_spec d p).2.2
  exact colour t

theorem width_part : width d (part p i) ≤ width d p := by
  apply ((original_spec d (part p i)).2.1 _).mp
  obtain ⟨t,h,_⟩ := (original_spec d p).2.2
  by_cases live : Nonempty (Fin (part p i).code.N)
  · obtain ⟨x⟩ := live
    obtain ⟨u,pull,_⟩ := trim d (inj p i) h.1 ⟨x,h.2.1 _⟩
    exact ⟨u,pull.presents h fun a b => (target_iff p i d a b).symm⟩
  · exact ⟨.empty ⟨0,width_pos p d⟩,trivial,fun x => (live ⟨x⟩).elim,
      fun x => (live ⟨x⟩).elim⟩

end HasseJump.Clique.Search.Parts
