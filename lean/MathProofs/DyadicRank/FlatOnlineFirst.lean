import MathProofs.DyadicRank.FlatOnlineHeld

/-! Read back the first submitted word, including after intervening
port changes. Reserve two final edit allowances for read and release. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {v : State} {t : Demand} {w : ℕ}

theorem Valid.put (h : Valid v t) (hw : 0 < w) (x : Word w) :
    Held (edit v (.put w x)).1.2 (t.next (.put w x)) t.gap x := by
  obtain ⟨a,g⟩ := h
  have he := g.write_spec (le_max_left v.slots (t.gap+1)) (le_max_left v.bits (t.used+w))
    (Nat.lt_of_succ_le (le_max_right _ _)) (le_max_right _ _) hw x
  obtain ⟨_,_,_,q,f,hq,_⟩ := he
  simp only [edit,g.image.gap_eq,g.image.tally_eq le_rfl,← g.lengths.gap,← g.lengths.size]
  exact ⟨q,f,hq⟩

theorem first_word (hw : 0 < w) (x : Word w) (ops : List Op) (ho : positive ops)
    (hi : Op.drop 0 ∉ ops) :
    let cmds := Op.put w x :: ops
    Held (drive initialState cmds).1 (cmds.foldl Demand.next start) 0 x := by
  have hg := (initial 0 0).gap.trans (Nat.eq_zero_of_le_zero (gap_spec (boot 0 0).1).1)
  have h := initial_valid.put hw x
  rw [hg] at h
  exact h.drive ho hi

def historyLimit (ops : List Op) :=
  let m := (need start ops).1
  let c := (need start ops).2
  let z := stop 0 m c
  let A := cursorWidth z
  ops.length*((20*A+27)*z+setup A 0 m c+editLimit m c)+2*editLimit m c

theorem history_charge (ops : List Op) (ho : positive ops) :
    let u := drive initialState ops
    u.2.1+2*editLimit u.1.slots u.1.bits ≤ historyLimit ops := by
  obtain ⟨_,hm,hc,_,hp,_⟩ := history ops ho
  dsimp only
  rw [hm,hc]
  exact Nat.add_le_add_right hp _

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
