import MathProofs.DyadicRank.FlatSpoolScan
import MathProofs.DyadicRank.FlatSpoolShift

/-! Test the handle before seeking and return immediately on
a zero field. A release preserves the entire written length. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)

def release (m c : ℕ) (s : Strip) (i : ℕ) : Strip × ℕ :=
  if i < m then
    let r := field c s i
    if r.1.val = 0 then (s,r.2) else
      let p := total c s i
      let z := total c s m
      let t := closeGap m c i p.1 r.1.val z.1 s
      (t.1,r.2+p.2+z.2+t.2)
  else (s,0)

theorem release_spec (m c : ℕ) (b : Bank) (i : ℕ) :
    let u := retire 0 m c b i
    Same b (release m c b.toList i) (u.1.2,u.2) := by
  by_cases hi : i < m
  · obtain ⟨hr,ha⟩ := field_spec c b i
    by_cases hw : (cell 0 c b i).1.val = 0
    · simp only [release,retire,ite_eq_left hi,hr,ite_eq_left hw]
      exact ⟨rfl,rfl,ha⟩
    · obtain ⟨hp,hb⟩ := total_spec c b i
      obtain ⟨hz,hc⟩ := total_spec c b m
      obtain ⟨he,hs,hd⟩ := closeGap_spec m c i (tally 0 c b i).1
        (cell 0 c b i).1.val (tally 0 c b m).1 b
      simp only [release,retire,ite_eq_left hi,hr,ite_eq_right hw,hp,hz]
      exact ⟨he,hs,add_cost (add_cost (add_cost ha hb) hc) hd⟩
  · simp only [release,retire,ite_eq_right hi]
    exact ⟨rfl,rfl,Nat.zero_le _⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
