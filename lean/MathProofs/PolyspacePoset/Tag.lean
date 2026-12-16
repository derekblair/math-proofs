import MathProofs.PolyspacePoset.Bins

/-! Recover every tagged bin with two ordinary tables. A final tag can
be deleted without losing any information needed for the new boundary.
This avoids carrying a distinguished identity through the insertion DP. -/

namespace PolyspacePoset

open Finset

variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]
variable {Q A : Finset α} {z : α} {w : List α} {k : ℕ} {xs : List α}

omit [DecidableLT α] in
theorem append_optional (f : Family Q A) (hz : z ∈ A) :
    Row Q A (k+1) (w ++ [z]) ↔ Row Q (A.erase z) k w := by
  constructor
  · intro h
    obtain ⟨hw,_,cross⟩ := good_append.mp h.good
    refine ⟨hw,?_,?_,?_⟩
    · intro x hx
      exact (List.mem_append.mp (h.core x hx)).resolve_right fun e =>
        f.apart z hz ((List.mem_singleton.mp e) ▸ hx)
    · intro x hx
      exact (h.allowed x (List.mem_append.mpr (.inl hx))).imp id fun a =>
        mem_erase.mpr ⟨(cross x hx z (by simp)).1,a⟩
    · have len := h.size
      simp only [List.length_append,List.length_singleton] at len
      omega
  · intro h
    have al (x) (hx : x ∈ w) : x ∈ Q ∨ x ∈ A :=
      (h.allowed x hx).imp id (fun a => (mem_erase.mp a).2)
    refine ⟨good_append.mpr ⟨h.good,by simp [Good],?_⟩,
      fun x hx => List.mem_append.mpr (.inl (h.core x hx)),?_,by simp [h.size,Nat.add_assoc]⟩
    · intro x hx y hy
      obtain rfl := List.mem_singleton.mp hy
      refine ⟨?_,f.maximal _ hz x (al x hx)⟩
      exact (h.allowed x hx).elim (fun u e => f.apart _ hz (e ▸ u))
        fun a => (mem_erase.mp a).1
    · intro x hx
      exact (List.mem_append.mp hx).elim (al x) fun u => .inr ((List.mem_singleton.mp u).symm ▸ hz)

def cap (z : α) (u : Key α) : Key α := (u.1, none, u.2.2 + boundary u.2.1 (some z))

theorem summary_cap (f : Family Q A) (hz : z ∈ A) (h : Row Q (A.erase z) k w) :
    summary Q (w ++ [z]) = cap z (summary Q w) := by
  have al (x) (e : w.getLast? = some x) : x ∈ Q ∨ x ∈ A :=
    (h.allowed x (List.mem_of_getLast? e)).imp id (fun a => (mem_erase.mp a).2)
  have he := optional_boundary f al (.inr hz)
  have t : token Q (some z) = none := by simp [token,f.apart z hz]
  have a : token Q (w ++ [z]).head? = token Q w.head? := by
    cases w with
    | nil => exact t
    | cons => rfl
  simp only [summary,cap,a,List.getLast?_append,List.getLast?_singleton,Option.some_or,t,
    bumps_append,List.head?_cons,he,show bumps [z] = 0 from rfl,Nat.add_zero]

/-- The row of words whose last label is the tag. -/
def terminal (z : α) (missing : Distribution α) : Distribution α :=
  fun k g => if k = 0 then 0 else missing (k-1) (fun u => g (cap z u))

theorem terminal_scores (f : Family Q A) (hz : z ∈ A) (k : ℕ) (g : Key α → ℕ) :
    terminal z (scores Q (A.erase z)) k g =
      ∑ w ∈ words Q A k, if w.getLast? = some z then g (summary Q w) else 0 := by
  rw [← sum_filter]
  cases k with
  | zero =>
    have e : {w ∈ words Q A 0 | w.getLast? = some z} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hm,hz'⟩ := mem_filter.mp hw
      have h := mem_words.mp hm
      have sub : insert z Q ⊆ w.toFinset := insert_subset
        (List.mem_toFinset.mpr (List.mem_of_getLast? hz'))
        (fun x hx => List.mem_toFinset.mpr (h.core x hx))
      have le := card_le_card sub
      rw [card_insert_of_notMem (f.apart z hz),List.toFinset_card_of_nodup h.good.nodup,
        h.size] at le
      omega
    simp [terminal,e]
  | succ k =>
    simp only [terminal,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,scores]
    apply sum_bij (fun w _ => w ++ [z])
    · intro w hw
      exact mem_filter.mpr ⟨mem_words.mpr ((append_optional f hz).mpr (mem_words.mp hw)),
        List.getLast?_eq_some_iff.mpr ⟨w,rfl⟩⟩
    · exact fun _ _ _ _ e => List.append_cancel_right e
    · intro w hw
      obtain ⟨a,b⟩ := mem_filter.mp hw
      obtain ⟨v,rfl⟩ := List.getLast?_eq_some_iff.mp b
      exact ⟨v,mem_words.mpr ((append_optional f hz).mp (mem_words.mp a)),rfl⟩
    · intro w hw
      rw [summary_cap f hz (mem_words.mp hw)]

theorem absent_scores (f : Family Q A) (hz : z ∈ A) (k : ℕ) (g : Key α → ℕ) :
    scores Q (A.erase z) k g =
      ∑ w ∈ words Q A k, if z ∉ w then g (summary Q w) else 0 := by
  have e : words Q (A.erase z) k = {w ∈ words Q A k | z ∉ w} := by
    ext w
    rw [mem_filter,mem_words,mem_words]
    constructor
    · intro h
      exact ⟨⟨h.good,h.core,fun x hx => (h.allowed x hx).imp id (fun u => (mem_erase.mp u).2),
        h.size⟩,fun u => (h.allowed z u).elim (f.apart z hz) (notMem_erase _ _)⟩
    · rintro ⟨h,a⟩
      exact ⟨h.good,h.core,fun x hx => (h.allowed x hx).imp id (fun u =>
        mem_erase.mpr ⟨fun eq => a (eq ▸ hx),u⟩),h.size⟩
  rw [scores,e,sum_filter]

/-- Scores are indexed by selection, terminal-tag bit, then the ordinary key. -/
def tagged (xs : List α) (Q A : Finset α) (z : α) (k : ℕ)
    (g : Bool → Bool → Key α → ℕ) : ℕ :=
  let allRows := bins xs Q A
  let missing := bins xs Q (A.erase z)
  let last := terminal z missing k
  missing k (g false false) + last (g true true) +
    (allRows k (g true false) - (missing k (g true false) + last (g true false)))

theorem tagged_correct (hn : xs.Nodup) (hq : Q ⊆ xs.toFinset) (f : Family Q A)
    (hz : z ∈ A) (k : ℕ) (g : Bool → Bool → Key α → ℕ) :
    tagged xs Q A z k g = ∑ w ∈ words Q A k,
      g (decide (z ∈ w)) (decide (w.getLast? = some z)) (summary Q w) := by
  have rem := f.restrict (Subset.refl Q) (erase_subset z A)
  let mid := fun w : List α => if z ∈ w ∧ w.getLast? ≠ some z then
    g true false (summary Q w) else 0
  have split : scores Q A k (g true false) = (∑ w ∈ words Q A k, mid w) +
      (scores Q (A.erase z) k (g true false) +
        terminal z (scores Q (A.erase z)) k (g true false)) := by
    rw [terminal_scores f hz,absent_scores f hz,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases h : w.getLast? = some z
    · simp [mid,h,List.mem_of_getLast? h]
    · by_cases a : z ∈ w <;> simp [mid,a,h]
  dsimp only [tagged]
  rw [bins_correct hn hq f,bins_correct hn hq rem,split,Nat.add_sub_cancel,
    terminal_scores f hz,absent_scores f hz,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : w.getLast? = some z
  · simp [mid,h,List.mem_of_getLast? h]
  · by_cases a : z ∈ w <;> simp [mid,h,a]

end PolyspacePoset
