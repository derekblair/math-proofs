import MathProofs.DyadicRank.StoredQuotPrice
import MathProofs.DyadicRank.MomentLocalRank
import MathProofs.DyadicRank.StoredFastLiteral

/-! The ready-to-run condition is checked before emitting a
single instruction. Coverage includes every old walk-count success. -/
namespace DyadicRank.StoredQuot
open Route (Input)
open StoredJet (Program)
open MomentLocal (quota)
variable {n p r U : ℕ} {N : Input n}

def capacity (N : Input n) := max (max (n+1) (Arena.entries N)) (count N (labels N))

theorem within (hr : 1 ≤ r) (hp : 3 ≤ p) :
    capacity N ≤ quota n (Arena.entries N) r p ↔
      count N (labels N) ≤ quota n (Arena.entries N) r p := by
  obtain ⟨hn,he⟩ := MomentLocal.quota_base n (Arena.entries N) hr hp
  rw [capacity,max_le_iff,and_iff_right (max_le hn he)]

theorem by_walks (hr : 1 ≤ r) (hp : 3 ≤ p)
    (hw : Sieve.Pinned.walks N ≤ quota n (Arena.entries N) r p) :
    capacity N ≤ quota n (Arena.entries N) r p :=
  (within hr hp).mpr ((count_le N _).trans hw)

theorem admitted (p : ℕ) (hu : capacity N ≤ U) :
    attempt N p U = some (generate N p) := by
  rw [attempt_eq,ite_eq_left (max_le_iff.mp hu).2]

theorem ready (hn : ∀ x, x ∉ N x) (hp : 0 < p) (hu : capacity N ≤ U) (q : ℕ) :
    let P := generate N p
    StoredFast.Literal q N P ∧ Tape.Ram.SimpleCode P.code ∧
      P.code.length ≤ U*rate p ∧ P.k+1 ≤ U*rate p := by
  obtain ⟨h,hh⟩ := max_le_iff.mp hu
  obtain ⟨ha,he⟩ := max_le_iff.mp h
  obtain ⟨hs,hk,hl⟩ := generate_spec N p
  have hx := hl.trans (fit p ha he hh)
  exact ⟨fun v => generate_eq hn hp v,hs,hx,hk.trans hx⟩

end DyadicRank.StoredQuot
