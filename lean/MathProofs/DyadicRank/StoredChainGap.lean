import MathProofs.DyadicRank.StoredChainGapWalk

/-! Fixed multiples of the quota can fail all three guards and
the walk fit. This does not assert a miss at an arbitrary varying
coefficient or a lower bound on the optimal tape. -/
noncomputable section
namespace DyadicRank.StoredChain.Gap
open MomentLocal (quota)
open StoredOrder (natural)
open StoredCover (load)
open StoredSynth (baseline chooseCode limited)
variable {m p : ℕ}

theorem obstruction (c p : ℕ) :
    ∃ (n : ℕ) (N : Route.Input n) (o : Order (Fin n)),
      (∀ x, x ∉ N x) ∧ bounded (Sparse.host N) 1 (depth o) o.vertices ∧
      test N = false ∧ c*quota n (Arena.entries N) 1 p < load N ∧
      StoredCover.select N p (c*quota n (Arena.entries N) 1 p) = none := by
  let m := 13*c+1
  have hh := (quota_lt c p (m := m) (Nat.lt_succ_self _)).trans_le (load_floor m)
  exact ⟨3*m,hostList (3*m),natural (3*m),loopless,rank_one _,rejects (by unfold m; omega),
    hh,StoredCover.miss hh p⟩

theorem dispatch_miss (c : ℕ) (hp : 0 < p) (hm : p ≤ m) (hc : 13*c < m) :
    let N := hostList (3*m)
    let L := c*quota (3*m) (Arena.entries N) 1 p
    test N = false ∧ StoredCover.select N p L = none ∧
      L < (baseline N p).code.length ∧
      chooseCode (baseline N p) L = fun q => limited (baseline N p) L q := by
  have hh := quota_lt c p hc
  have hl := hh.trans_le (walk_floor hp hm)
  refine ⟨rejects (by omega),StoredCover.miss (hh.trans_le (load_floor m)) p,hl,?_⟩
  rw [chooseCode,ite_eq_right (not_le.mpr hl)]

end DyadicRank.StoredChain.Gap
