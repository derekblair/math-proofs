import MathProofs.HasseJump.CountWord
import Mathlib.Data.List.Dedup

/-! # Keep the last representative of each decoded key

Equal keys need not have equal codes. A reverse scan keeps the order
of the last occurrences, which matters for relative addresses.
-/

namespace HasseJump.CountProgram.Distinct
open HasseTreedepth Param
variable {A B : Type} (same : A → A → Bool)

private def push (t : List A) (x : A) : List A :=
  bif t.any (same x) then t else x :: t

def keep (t : List A) : List A := t.reverse.foldl (push same) []

private theorem step (x : A) (t : List A) :
    keep same (x :: t) = push same (keep same t) x := by
  simp only [keep,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem subset (t : List A) : ∀ x ∈ keep same t, x ∈ t := by
  induction t with
  | nil => simp [keep]
  | cons a t ih =>
    intro x h
    rw [step,push] at h
    cases e : (keep same t).any (same a) with
    | true =>
      rw [e,Bool.cond_true] at h
      exact List.mem_cons_of_mem _ (ih x h)
    | false =>
      rw [e,Bool.cond_false,List.mem_cons] at h
      exact List.mem_cons.mpr (h.imp_right (ih x))

theorem decode [DecidableEq B] (key : A → B)
    (cmp : ∀ x y, same x y = true ↔ key x = key y) (t : List A) :
    (keep same t).map key = (t.map key).dedup := by
  induction t with
  | nil => simp [keep]
  | cons x t ih =>
    have seen : (keep same t).any (same x) = true ↔ key x ∈ (keep same t).map key := by
      simp only [List.any_eq_true,cmp,List.mem_map]
      exact ⟨fun ⟨y,m,e⟩ => ⟨y,m,e.symm⟩,fun ⟨y,m,e⟩ => ⟨y,m,e.symm⟩⟩
    rw [ih,List.mem_dedup] at seen
    rw [step,push,List.map_cons]
    by_cases h : key x ∈ t.map key
    · rw [seen.mpr h,Bool.cond_true,List.dedup_cons_of_mem h,ih]
    · have miss := Bool.eq_false_iff.mpr (mt seen.mp h)
      rw [miss,Bool.cond_false,List.map_cons,List.dedup_cons_of_notMem h,ih]

variable [Code A]

private theorem fold_size (t : List A) : csize (t.foldl (push same) []) ≤ csize t := by
  induction t using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton t x ih =>
    have h := csize_append t [x]
    rw [csize_cons,csize_nil] at h
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,push]
    cases (t.foldl (push same) []).any (same x) with
    | false => rw [Bool.cond_false,csize_cons]; omega
    | true => rw [Bool.cond_true]; omega

theorem pts_keep {M : CostModel} (test : PTS M fun q : A × A => same q.1 q.2) :
    PTS M (keep same) := by
  have eq : PTS M fun q : (Unit × List A × A) × A => same q.1.2.2 q.2 :=
    (PTS.fst.snd'.snd'.pair PTS.snd).comp test
  have op : PTS M fun q : Unit × List A × A => push same q.2.1 q.2.2 :=
    PTS.cond' (pts_anyB PTS.snd.fst' eq) PTS.snd.fst'
      (PTS.cons' PTS.snd.snd' PTS.snd.fst')
  have rev : PTS M fun t : List A => t.reverse := Frontier.pts_reverse PTS.ident
  refine CountWord.pts_fold (fun _ : Unit => push same) op (PTS.const ())
    (PTS.const ([] : List A)) rev rev.2 ?_
  intro t i _
  have takeSize (l : List A) (j : ℕ) : csize (l.take j) ≤ csize l := by
    have h := csize_append (l.take j) (l.drop j)
    rw [List.take_append_drop] at h
    exact Nat.le_of_succ_le_succ
      ((Nat.add_le_add_left (one_le_csize (l.drop j)) (csize (l.take j))).trans_eq h.symm)
  exact (fold_size same (t.reverse.take i)).trans (takeSize t.reverse i)

end HasseJump.CountProgram.Distinct
