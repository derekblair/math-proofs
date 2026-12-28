import MathProofs.DyadicRank.FlatCappedSplit

/-! One field and the word itself are necessary and sufficient for
admission on a blank tape. Initial refusal makes no tape contacts. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word)
open Cache.Slots.Deferred (cursorWidth)
variable {A B w : ℕ}

def blank : Deck := ⟨0,0,[]⟩

theorem first_test (ha : B+1 = 2^A) (x : Word w) :
    let u := preflight A blank (.put w x)
    (u.1.1 = true ↔ cursorWidth w+w ≤ B) ∧
      (B < cursorWidth w+w → u = ((false,blank),reserveFee A 0 1 w)) := by
  have he := reserve_eq A 0 1 w
  rw [Nat.zero_add,Nat.one_mul,← ha] at he
  have hm : max 0 (0+1) = 1 := by decide
  have hc : max 0 (0+w) = w := by rw [Nat.zero_add,max_eq_right (Nat.zero_le _)]
  dsimp only [preflight,blank,vacancy,total]
  rw [hm,hc,he]
  by_cases hs : cursorWidth w+w ≤ B
  · rw [ite_eq_left (Nat.lt_succ_of_le hs)]
    exact ⟨iff_of_true (by simp) hs,fun h => (Nat.not_lt_of_ge hs h).elim⟩
  · rw [ite_eq_right (fun ht => hs (Nat.le_of_lt_succ ht))]
    simp [hs]

theorem first_refused (ha : B+1 = 2^A) (x : Word w) (ops : List Op)
    (hs : B < cursorWidth w+w) :
    finiteRun A blank (.put w x :: ops) = ((false,blank),reserveFee A 0 1 w) := by
  rw [finiteRun,(first_test ha x).2 hs]

theorem first_cut (ha : B+1 = 2^A) (x : Word w) (ops : List Op)
    (hs : cursorWidth w+w ≤ B) :
    ∃ front rest, ops = front ++ rest ∧ Cut A blank (.put w x :: front) rest := by
  have h := (first_test ha x).1.mpr hs
  generalize he : preflight A blank (.put w x) = z at h
  obtain ⟨⟨s,b⟩,k⟩ := z
  change s = true at h
  subst s
  obtain ⟨front,rest,ho,hc⟩ := splitRun A b ops
  refine ⟨front,rest,ho,?_⟩
  simp only [Cut,finiteRun,he]
  exact hc

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
