import MathProofs.DyadicRank.FlatInPlaceHeld

/-! The end of the history determines the price for the final
read and release. Include any extension exactly once. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
variable {b : Bank} {w : ℕ} {ops : List Op}

theorem first_word (b : Bank) (hw : 0 < w) (x : Word w) (ho : positive ops)
    (hi : Op.drop 0 ∉ ops) :
    let cmds := Op.put w x :: ops
    Held (drive (beginAt b) cmds).1 (cmds.foldl Demand.next start) 0 x := by
  have hg := (initial 0 0).gap.trans (Nat.eq_zero_of_le_zero (gap_spec (boot 0 0).1).1)
  have h := (initial_valid b).put hw x
  rw [hg] at h
  exact h.run ho hi

def limit (b : Bank) (ops : List Op) :=
  allowance ops+(footprint ops-b.size)+2*editLimit (need start ops).1 (need start ops).2

theorem history_charge (b : Bank) (ho : positive ops) :
    let u := drive (beginAt b) ops
    u.2.1+u.2.2+2*editLimit u.1.slots u.1.bits ≤ limit b ops := by
  obtain ⟨_,hm,hc,_,hu,hp⟩ := history b ho
  dsimp only
  rw [hm,hc,hu]
  exact Nat.add_le_add_right (Nat.add_le_add_right hp _) _

theorem fixed_word (hw : 0 < w) (x : Word w) (ho : positive ops)
    (hi : Op.drop 0 ∉ ops) (hs : footprint (.put w x :: ops) ≤ b.size) :
    let cmds := Op.put w x :: ops
    let u := fixed (beginAt b) cmds
    u.1.1 = true ∧ Held u.1.2 (cmds.foldl Demand.next start) 0 x ∧
      u.2+2*editLimit u.1.2.slots u.1.2.bits ≤ limit b cmds := by
  have hh : positive (.put w x :: ops) := ⟨hw,ho⟩
  obtain ⟨he,hr,_,hp,_⟩ := fixed_spec hh hs
  obtain ⟨_,hm,hc,_⟩ := history b hh
  dsimp only
  refine ⟨he,?_,?_⟩
  · rw [hr]
    exact first_word b hw x ho hi
  · rw [hr,hm,hc,limit,Nat.sub_eq_zero_of_le hs,Nat.add_zero]
    exact Nat.add_le_add_right hp _

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
