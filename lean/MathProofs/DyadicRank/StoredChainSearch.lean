import MathProofs.DyadicRank.StoredChainSelect
import MathProofs.DyadicRank.StoredChainOrder
import MathProofs.DyadicRank.StoredChainGap

/-! The chain test succeeds before building an expansion, including
on the earlier obstruction. A single extra arc can force a fallback. -/
namespace DyadicRank.StoredChain
open Route (Input)
open StoredOrder (tournament both_miss)
open StoredSynth (tests trials cutoff)
open MomentLocal (quota)
variable {n m p U b : ℕ}

def search (N : Input n) (p U L : ℕ) (qs : List ℕ) : ℕ × ℕ :=
  if test N then (0,0) else StoredCover.search N p U L qs

theorem counts (N : Input n) (p U L : ℕ) (qs : List ℕ) :
    search N p U L qs = if test N = true ∨ StoredCover.load N ≤ U then (0,0)
      else (tests N p L qs,StoredSynth.visits N p L qs) := by
  rw [search,StoredCover.counts]
  cases test N <;> simp

theorem search_bound (N : Input n) (p U L : ℕ) (qs : List ℕ) (hq : ∀ q ∈ qs, q ≤ 2^b) :
    let s := (2+p)*n
    let T := trials s (cutoff n p L)
    let a := search N p U L qs
    a.1 ≤ qs.length*T ∧ a.2 ≤ qs.length*((T+1)*(2^b)^s) := by
  dsimp only
  rw [counts]
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · exact ⟨StoredSynth.tests_bound N p L qs,StoredSynth.visits_bound N p L qs hq⟩

theorem rescue (c p L : ℕ) (hm : 13*c < m) (qs : List ℕ) :
    let N := tournament (3*m)
    let U := c*quota (3*m) (Arena.entries N) 1 p
    StoredCover.select N p U = none ∧ select N p U = some (generate N p) ∧
      search N p U L qs = (0,0) := by
  obtain ⟨ha,hb⟩ := both_miss c p hm
  have ht := (test_iff _).mpr (tournament_law (3*m))
  exact ⟨StoredCover.miss (N := tournament (3*m)) (lt_min ha hb) p,
    by simp [select,ht],by simp [search,ht]⟩

theorem triple_miss (c p : ℕ) :
    ∃ (n : ℕ) (N : Input n) (o : Order (Fin n)),
      (∀ x, x ∉ N x) ∧ bounded (Sparse.host N) 1 (depth o) o.vertices ∧
      select N p (c*quota n (Arena.entries N) 1 p) = none := by
  obtain ⟨n,N,o,hn,hr,ht,_,hs⟩ := Gap.obstruction c p
  exact ⟨n,N,o,hn,hr,by simp [select,ht,hs]⟩

end DyadicRank.StoredChain
