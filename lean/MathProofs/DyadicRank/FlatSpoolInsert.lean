import MathProofs.DyadicRank.FlatSpoolScan
import MathProofs.DyadicRank.FlatSpoolShift

/-! Recheck the two capacities on the new tape. Return the
handle as well as the data, even though the history only needs the latter. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)

def placeWord {w : ℕ} (m c : ℕ) (s : Strip) (x : Word w) : (Option ℕ × Strip) × ℕ :=
  let j := vacancy c s m 0
  let z := total c s m
  if 0 < w ∧ j.1 < m ∧ z.1+w ≤ c then
    let p := total c s j.1
    let t := openGap m c j.1 p.1 z.1 s x
    ((some j.1,t.1),j.2+z.2+p.2+t.2)
  else ((none,s),j.2+z.2)

theorem placeWord_spec {w : ℕ} (m c : ℕ) (b : Bank) (x : Word w) :
    let t := placeWord m c b.toList x
    let u := insert 0 m c b x
    t.1.1 = u.1.1 ∧ Same b (t.1.2,t.2) (u.1.2,u.2) := by
  obtain ⟨hj,ha⟩ := vacancy_spec c b m 0
  obtain ⟨hz,hb⟩ := total_spec c b m
  let i := (findGap 0 c b m 0).1
  let z := (tally 0 c b m).1
  dsimp only [placeWord,insert]
  rw [hj,hz]
  by_cases he : 0 < w ∧ i < m ∧ z+w ≤ c
  · obtain ⟨hp,hc⟩ := total_spec c b i
    obtain ⟨hr,hs,hd⟩ := openGap_spec m c i (tally 0 c b i).1 z b x
    unfold i z at he
    simp only [ite_eq_left he]
    rw [hp]
    exact ⟨trivial,hr,hs,add_cost (add_cost (add_cost ha hb) hc) hd⟩
  · unfold i z at he
    simp only [ite_eq_right he]
    exact ⟨trivial,rfl,rfl,add_cost ha hb⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
