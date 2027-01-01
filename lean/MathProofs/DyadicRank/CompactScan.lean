import MathProofs.DyadicRank.CompactLayout

/-! The first vacancy comes from a length scan. Separately sum the
lengths up to a given boundary and count the directory probes. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
open Cache.Slots.Deferred (cursorWidth)
open Slab (fetch fetch_probes)
variable {m c : ℕ}

def Pool.tally (a : Pool m c) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | k+1 =>
    let t := a.tally k
    let r := fetch (cursorWidth c) (k*cursorWidth c) a.table
    (t.1+r.1.val,t.2+r.2)

theorem tally_eq (a : Pool m c) (k : ℕ) : a.tally k = (a.pos k,k*cursorWidth c) := by
  induction k with
  | zero => simp only [Pool.tally,Pool.pos,Nat.zero_mul]
  | succ k ih =>
    simp only [Pool.tally,ih,fetch_probes,Nat.succ_mul,Pool.pos,Pool.len,Slab.load]

def search (a : Pool m c) : ℕ → ℕ → ℕ × ℕ
  | 0, i => (i,0)
  | k+1, i =>
    let r := fetch (cursorWidth c) (i*cursorWidth c) a.table
    if r.1.val = 0 then (i,r.2) else
      let t := search a k (i+1)
      (t.1,t.2+r.2)

theorem search_spec (a : Pool m c) (k i : ℕ) :
    let t := search a k i
    i ≤ t.1 ∧ t.1 ≤ i+k ∧ (t.1 < i+k → a.len t.1 = 0) ∧
      (∀ j, i ≤ j → j < t.1 → a.len j ≠ 0) ∧
      t.2 = min (t.1-i+1) k * cursorWidth c := by
  induction k generalizing i with
  | zero =>
    exact ⟨le_rfl,le_rfl,fun h => (Nat.lt_irrefl i h).elim,
      fun _ hj ht => (not_lt_of_ge hj ht).elim,by simp [search]⟩
  | succ k ih =>
    have he : (fetch (cursorWidth c) (i*cursorWidth c) a.table).1.val = a.len i := rfl
    simp only [search,he,fetch_probes]
    by_cases hl : a.len i = 0
    · rw [ite_eq_left hl]
      refine ⟨le_rfl,by omega,fun _ => hl,fun _ _ _ => by omega,?_⟩
      change cursorWidth c = min (i-i+1) (k+1) * cursorWidth c
      rw [show min (i-i+1) (k+1) = 1 by omega,one_mul]
    · rw [ite_eq_right hl]
      obtain ⟨hb,hu,hg,hp,hc⟩ := ih (i+1)
      refine ⟨by omega,by omega,fun h => hg (by omega),?_,?_⟩
      · intro j hj ht
        rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · exact hl
        · exact hp j hlt ht
      · rw [hc,← Nat.succ_mul]
        exact congrArg (· * cursorWidth c) (by omega)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
