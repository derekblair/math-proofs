import MathProofs.HasseJump.CountTip
import MathProofs.HasseJump.CountTargetCost

/-! # Endpoints of nonnegative covers and one witness per open interval

The test uses the numerical value, so a negative sign with zero magnitude
still makes both endpoints active. Every ordered pair of active names
contributes at most one more name. Repeated witnesses are kept just once.
-/

namespace HasseJump.Clique.Active
open HasseTreedepth Param CountProgram
open Targets (Source nonneg)

variable (x : Source)

def wt := Targets.signed x.1.code.N x.2

def usable (i j : ℕ) := entry (coverRows x.1.code) i j && nonneg x.2 (i,j)

def incident (i : ℕ) := (List.range x.1.code.N).any fun j => usable x i j || usable x j i

def active (i : Fin x.1.code.N) : Prop := incident x i.val = true

theorem usable_iff (i j : Fin x.1.code.N) :
    usable x i.val j.val = true ↔ Covers x.1.code.rel i j ∧ 0 ≤ wt x (i,j) := by
  rw [usable,Bool.and_eq_true,entry_coverRows x.1.code i j,coversB_eq_true]
  exact and_congr Iff.rfl (Targets.nonneg_eq x.2 (i,j))

theorem ends (i j : Fin x.1.code.N) (h : Covers x.1.code.rel i j) (ok : 0 ≤ wt x (i,j)) :
    active x i ∧ active x j := by
  have bit := (usable_iff x i j).mpr ⟨h,ok⟩
  unfold active incident
  exact ⟨List.any_eq_true.mpr ⟨j.val,List.mem_range.mpr j.isLt,Bool.or_eq_true_iff.mpr (.inl bit)⟩,
    List.any_eq_true.mpr ⟨i.val,List.mem_range.mpr i.isLt,Bool.or_eq_true_iff.mpr (.inr bit)⟩⟩

theorem active_iff (i : Fin x.1.code.N) :
    active x i ↔ ∃ j : Fin x.1.code.N,
      (Covers x.1.code.rel i j ∧ 0 ≤ wt x (i,j)) ∨
      (Covers x.1.code.rel j i ∧ 0 ≤ wt x (j,i)) := by
  rw [active,incident,List.any_eq_true]
  constructor
  · rintro ⟨j,hj,h⟩
    let v : Fin x.1.code.N := ⟨j,List.mem_range.mp hj⟩
    exact ⟨v,(Bool.or_eq_true_iff.mp h).imp (usable_iff x i v).mp (usable_iff x v i).mp⟩
  · rintro ⟨j,h⟩
    exact ⟨j.val,List.mem_range.mpr j.isLt,Bool.or_eq_true_iff.mpr
      (h.imp (usable_iff x i j).mpr (usable_iff x j i).mpr)⟩

def endpoints := (List.range x.1.code.N).filter (incident x)

def amount := (endpoints x).length

theorem mem_endpoints (a : Fin x.1.code.N) : a.val ∈ endpoints x ↔ active x a := by
  rw [endpoints,List.mem_filter,List.mem_range,and_iff_right a.isLt,active]

open scoped Classical in
theorem amount_eq :
    amount x = (Finset.univ.filter (active x)).card := by
  let l := (List.finRange x.1.code.N).filter fun i => incident x i.val
  have nd : l.Nodup := (List.nodup_finRange _).filter _
  have eq : Finset.univ.filter (active x) = l.toFinset := by
    ext a
    simp [l,active]
  rw [eq,List.toFinset_card_of_nodup nd,amount,endpoints,← List.map_coe_finRange_eq_range,
    List.filter_map,List.length_map] <;> rfl

theorem amount_le : amount x ≤ x.1.code.N := by
  unfold amount endpoints
  exact (List.length_filter_le _ _).trans_eq List.length_range

def middle (e : ℕ × ℕ) (z : ℕ) :=
  !incident x z && (entry (rowsOf x.1.code.lt) e.1 z && entry (rowsOf x.1.code.lt) z e.2)

def choices (e : ℕ × ℕ) := (List.range x.1.code.N).filter (middle x e)

theorem choices_iff (a b z : Fin x.1.code.N) :
    z.val ∈ choices x (a.val,b.val) ↔
      ¬active x z ∧ x.1.code.rel a z ∧ x.1.code.rel z b := by
  rw [choices,List.mem_filter,List.mem_range,and_iff_right z.isLt,middle,Bool.and_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,Bool.and_eq_true]
  rw [entry_rowsOf x.1.code a.isLt z.isLt,entry_rowsOf x.1.code z.isLt b.isLt] <;> exact Iff.rfl

def takeFirst (l : List ℕ) := bif decide (0 < l.length) then [l.getD 0 0] else []

theorem takeFirst_sub {l : List ℕ} {i : ℕ} (h : i ∈ takeFirst l) : i ∈ l := by
  cases l with
  | nil => simp [takeFirst] at h
  | cons a l =>
    simp [takeFirst] at h
    exact List.mem_cons.mpr (.inl h)

theorem takeFirst_hit {l : List ℕ} {i : ℕ} (h : i ∈ l) : ∃ j, j ∈ takeFirst l := by
  cases l with
  | nil => simp at h
  | cons a l => exact ⟨a,by simp [takeFirst]⟩

def retained :=
  (endpoints x ++ ((endpoints x).product (endpoints x)).flatMap fun e =>
    takeFirst (choices x e)).dedup

theorem retained_le : (retained x).length ≤ amount x + amount x * amount x := by
  unfold retained
  apply (List.dedup_sublist _).length_le.trans
  rw [List.length_append]
  unfold amount
  apply Nat.add_le_add_left
  refine (length_flatMap_le_one _ (fun e => takeFirst (choices x e))
    (fun e _ => length_cond_le_one (decide (0 < (choices x e).length))
      ((choices x e).getD 0 0))).trans_eq ?_
  exact List.length_product (endpoints x) (endpoints x)

theorem in_range (i : ℕ) (h : i ∈ retained x) : i < x.1.code.N := by
  rw [retained,List.mem_dedup,List.mem_append] at h
  rcases h with a | b
  · exact List.mem_range.mp (List.mem_filter.mp a).1
  · obtain ⟨e,_,hit⟩ := List.mem_flatMap.mp b
    exact List.mem_range.mp (List.mem_filter.mp (takeFirst_sub hit)).1

theorem endpoint_mem (a : Fin x.1.code.N) (h : active x a) : a.val ∈ retained x :=
  List.mem_dedup.mpr (List.mem_append.mpr (.inl ((mem_endpoints x a).mpr h)))

theorem chosen (a b z : Fin x.1.code.N) (ha : active x a) (hb : active x b)
    (hz : ¬active x z) (l : x.1.code.rel a z) (r : x.1.code.rel z b) :
    ∃ i ∈ retained x, i ∈ choices x (a.val,b.val) := by
  obtain ⟨i,hi⟩ := takeFirst_hit ((choices_iff x a b z).mpr ⟨hz,l,r⟩)
  refine ⟨i,?_,takeFirst_sub hi⟩
  rw [retained,List.mem_dedup,List.mem_append]
  exact .inr (List.mem_flatMap.mpr ⟨(a.val,b.val),List.mem_product.mpr
    ⟨(mem_endpoints x a).mpr ha,(mem_endpoints x b).mpr hb⟩,hi⟩)

end HasseJump.Clique.Active
