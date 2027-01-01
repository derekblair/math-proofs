import MathProofs.DyadicRank.ElasticBits

/-! Return the first gap or the end, and count the flags actually
examined. The end itself has no flag to probe. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
open Slab (Bank)
variable {w : ℕ}

def scan (w : ℕ) (a : Bank) : ℕ → ℕ → ℕ × ℕ
  | 0, i => (i,0)
  | k+1, i =>
    if flag w a i = 1 then
      let t := scan w a k (i+1)
      (t.1,t.2+1)
    else (i,1)

theorem scan_spec (w : ℕ) (a : Bank) (k i : ℕ) :
    let t := scan w a k i
    i ≤ t.1 ∧ t.1 ≤ i+k ∧ (t.1 < i+k → flag w a t.1 ≠ 1) ∧
      (∀ j, i ≤ j → j < t.1 → flag w a j = 1) ∧ t.2 = min (t.1-i+1) k := by
  induction k generalizing i with
  | zero =>
    exact ⟨le_rfl,le_rfl,fun h => (Nat.lt_irrefl i h).elim,
      fun _ hj ht => (not_lt_of_ge hj ht).elim,by simp [scan]⟩
  | succ k ih =>
    by_cases hf : flag w a i = 1
    · obtain ⟨hl,hu,hf',hp,hc⟩ := ih (i+1)
      simp only [scan,ite_eq_left hf]
      refine ⟨by omega,by omega,fun h => hf' (by omega),?_,by omega⟩
      intro j hj ht
      rcases Nat.eq_or_lt_of_le hj with he | he
      · rw [← he]; exact hf
      · exact hp j he ht
    · simp only [scan,ite_eq_right hf]
      exact ⟨le_rfl,by omega,fun _ => hf,fun _ _ _ => by omega,by omega⟩

def Store.next (s : Store w) := (scan w s.bits s.count 0).1

theorem next_spec (s : Store w) :
    s.next ≤ s.count ∧ s.read s.next = none ∧ (∀ j < s.next, s.read j ≠ none) ∧
      (scan w s.bits s.count 0).2 = min (s.next+1) s.count := by
  obtain ⟨_,hu,hf,hp,hc⟩ := scan_spec w s.bits s.count 0
  rw [zero_add] at hu hf
  rw [Nat.sub_zero] at hc
  refine ⟨hu,?_,fun j hj => (read_live s j).mpr
    ⟨hj.trans_le hu,hp j (Nat.zero_le _) hj⟩,hc⟩
  by_cases hi : s.next < s.count
  · have h : flag w s.bits s.next ≠ 1 := hf hi
    rw [Store.read,ite_eq_left hi,view,ite_eq_right h]
  · rw [Store.read,ite_eq_right hi]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
