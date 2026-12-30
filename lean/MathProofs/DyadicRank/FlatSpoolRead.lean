import MathProofs.DyadicRank.FlatSpoolScan
import MathProofs.DyadicRank.FlatRead

/-! A vacant or wrong-width handle cannot trigger a data
read. The successful branch counts both directory passes and data. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)

def lookup (m c : ℕ) (s : Strip) (i w : ℕ) : Option (Word w) × ℕ :=
  if i < m then
    let r := field c s i
    if 0 < w ∧ r.1.val = w then
      let p := total c s i
      let t := getWord w (base 0 m c+p.1) s
      (some t.1,r.2+p.2+t.2)
    else (none,r.2)
  else (none,0)

theorem lookup_spec (m c : ℕ) (b : Bank) (i w : ℕ) :
    let t := lookup m c b.toList i w
    let u := reader 0 m c b i w
    t.1 = u.1 ∧ t.2 ≤ price b.size*u.2 := by
  by_cases hi : i < m
  · obtain ⟨hr,ha⟩ := field_spec c b i
    by_cases hw : 0 < w ∧ (cell 0 c b i).1.val = w
    · obtain ⟨hp,hb⟩ := total_spec c b i
      obtain ⟨he,hc⟩ := getWord_spec w (base 0 m c+(tally 0 c b i).1) b
      simp only [lookup,reader,ite_eq_left hi,hr,ite_eq_left hw,hp,he]
      exact ⟨trivial,add_cost (add_cost ha hb) hc⟩
    · simp only [lookup,reader,ite_eq_left hi,hr,ite_eq_right hw]
      exact ⟨trivial,ha⟩
  · simp only [lookup,reader,ite_eq_right hi]
    exact ⟨trivial,Nat.zero_le _⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
