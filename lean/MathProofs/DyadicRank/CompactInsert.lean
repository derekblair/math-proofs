import MathProofs.DyadicRank.CompactOpen
import MathProofs.DyadicRank.CompactScan

/-! Test the directory and the total demand before the first write.
Exactly the occupied suffix moves. No vacant payload is copied. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
open Slab (put put_probes)
open Arena (Word narrow)
open Cache.Slots.Deferred (cursorWidth)
variable {m c w : ℕ} {a : Pool m c}

def Pool.gap (a : Pool m c) := (search a m 0).1

def Pool.scanCost (a : Pool m c) := min (a.gap+1) m * cursorWidth c + m*cursorWidth c

def Pool.insertCost (a : Pool m c) (w : ℕ) :=
  a.scanCost + a.gap*cursorWidth c + 2*a.tailSize a.gap + w + cursorWidth c

theorem gap_spec (a : Pool m c) :
    a.gap ≤ m ∧ (a.gap < m → a.len a.gap = 0) ∧
      (∀ j < a.gap, a.len j ≠ 0) ∧
      search a m 0 = (a.gap,min (a.gap+1) m * cursorWidth c) := by
  obtain ⟨_,hu,hg,hp,hc⟩ := search_spec a m 0
  rw [zero_add] at hu hg
  rw [Nat.sub_zero] at hc
  exact ⟨hu,hg,fun j => hp j (Nat.zero_le _),Prod.ext rfl hc⟩

theorem gap_lt (a : Pool m c) : a.gap < m ↔ ∃ i < m, a.len i = 0 := by
  obtain ⟨_,hg,hp,_⟩ := gap_spec a
  refine ⟨fun h => ⟨a.gap,h,hg h⟩,?_⟩
  rintro ⟨i,hi,he⟩
  by_contra hn
  exact hp i (by omega) he

abbrev Pool.Room (a : Pool m c) (w : ℕ) := 0 < w ∧ a.gap < m ∧ a.pos m+w ≤ c

def Pool.insert (a : Pool m c) (x : Word w) : (Option ℕ × Pool m c) × ℕ :=
  let d := cursorWidth c
  let j := search a m 0
  let z := a.tally m
  if 0 < w ∧ j.1 < m ∧ z.1+w ≤ c then
    let k := a.tally j.1
    let r := right k.1 (k.1+w) a.data (z.1-k.1)
    let t := put w k.1 x r.1
    let b := put d (j.1*d) (narrow d w) a.table
    ((some j.1,⟨b.1,t.1⟩),j.2+z.2+k.2+r.2+t.2+b.2)
  else ((none,a),j.2+z.2)

theorem insert_eq (h : a.Fits) (x : Word w) :
    a.insert x = if a.Room w then ((some a.gap,a.place a.gap x),a.insertCost w)
      else ((none,a),a.scanCost) := by
  have hs := (gap_spec a).2.2.2
  unfold Pool.Room
  by_cases hr : 0 < w ∧ a.gap < m ∧ a.pos m+w ≤ c
  · have hg := (gap_spec a).2.1 hr.2.1
    have hm := (place_spec h hr.2.1 hg x hr.1 hr.2.2).2.2
    simp only [Pool.insert,hs,tally_eq,ite_eq_left hr,hm,put_probes,Pool.insertCost,Pool.scanCost,
      Pool.place,Pool.replace,Slab.store]
  · simp only [Pool.insert,hs,tally_eq,ite_eq_right hr,Pool.scanCost]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
