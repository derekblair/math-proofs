import MathProofs.HasseJump.BagLeafSegment

/-! # Enumerating typical words without scanning the full word space

Every suffix of a typical word is typical. Prepend one letter to each
previous survivor and test immediately. The same single exponential
bound holds at every stage, even before reaching the length cutoff.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Profile

variable {K d x : ℕ} {w : List ℕ}

theorem typical_tail (h : Typical (x :: w)) : Typical w := by
  constructor
  · intro i hi
    exact h.adjacent (i+1) (by simp only [List.length_cons]; omega)
  intro i j far hj cover
  refine h.span (i+1) (j+1) (by omega) (by simp only [List.length_cons]; omega) ?_
  intro t lo hi
  cases t with
  | zero => omega
  | succ t => exact cover t (by omega) (by omega)

theorem typical_test : Profile.choices w = [] ↔ Typical w := by
  refine ⟨typical_of_empty,?_⟩
  intro h
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨i,j⟩ m
  obtain ⟨lt,hj,rule,all⟩ := Profile.choice_iff.mp m
  by_cases far : i+1 < j
  · exact h.span i j far hj (fun t lo hi => all t (List.mem_range.mpr (by omega)) lo hi)
  have eq := rule.resolve_left far
  rw [show j = i+1 by omega] at hj eq
  exact h.adjacent i hj eq

def suffixes (K : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | d+1 =>
    let prev := suffixes K d
    insert [] (((range (K+1)).biUnion fun x => prev.image (List.cons x)).filter
      fun s => Profile.choices s = [])

theorem mem_suffixes :
    w ∈ suffixes K d ↔ w.length ≤ d ∧ Typical w ∧ ∀ x ∈ w, x ≤ K := by
  induction d generalizing w with
  | zero =>
    cases w with
    | nil => exact iff_of_true (mem_singleton_self _) ⟨le_rfl,typical_of_empty rfl,by simp⟩
    | cons => simp [suffixes]
  | succ d ih =>
    cases w with
    | nil => exact iff_of_true (mem_insert_self _ _) ⟨Nat.zero_le _,typical_of_empty rfl,by simp⟩
    | cons x w =>
      rw [suffixes,mem_insert,or_iff_right (by simp),mem_filter,mem_biUnion,typical_test]
      constructor
      · rintro ⟨⟨y,hy,p⟩,ok⟩
        obtain ⟨v,hv,eq⟩ := mem_image.mp p
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        obtain ⟨len,_,bound⟩ := ih.mp hv
        exact ⟨Nat.succ_le_succ len,ok,
          List.forall_mem_cons.mpr ⟨Nat.le_of_lt_succ (mem_range.mp hy),bound⟩⟩
      rintro ⟨len,ok,bound⟩
      obtain ⟨hx,rest⟩ := List.forall_mem_cons.mp bound
      exact ⟨⟨x,mem_range.mpr (Nat.lt_succ_of_le hx),mem_image.mpr
        ⟨w,ih.mpr ⟨Nat.le_of_succ_le_succ len,typical_tail ok,rest⟩,rfl⟩⟩,ok⟩

def words (K : ℕ) := (suffixes K (2*K+1)).erase []

theorem mem_words :
    w ∈ words K ↔ w ≠ [] ∧ Typical w ∧ ∀ x ∈ w, x ≤ K := by
  rw [words,mem_erase,mem_suffixes]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.2.1.length_le h.2.2,h.2⟩⟩

theorem stage_card (K d : ℕ) :
    ((suffixes K d).erase []).card ≤ (K+1) * (2^(K+1) * 2^(K+1)) := by
  apply Typical.card_le
  · intro w hw
    exact List.length_pos_iff.mpr (mem_erase.mp hw).1
  · exact fun _ hw => (mem_suffixes.mp (mem_erase.mp hw).2).2.1
  exact fun _ hw => (mem_suffixes.mp (mem_erase.mp hw).2).2.2

theorem reduce_mem (ne : w ≠ []) (cap : ∀ x ∈ w, x ≤ K) : reduce w ∈ words K := by
  obtain ⟨⟨_,h⟩,ok⟩ := reduce_spec w
  exact mem_words.mpr ⟨mt (below_empty h).mp ne,ok,h.cap cap⟩

end HasseJump.Frontier.Detour.Leaf
