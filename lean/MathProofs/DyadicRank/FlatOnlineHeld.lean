import MathProofs.DyadicRank.FlatOnlineHistory
import MathProofs.DyadicRank.FlatSupplyHold

/-! A word with a protected handle survives an arbitrary positive
history. The bank and the address width may change repeatedly. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {v : State} {t : Demand} {i w : ℕ} {x : Word w} {op : Op} {ops : List Op}

def Held (v : State) (t : Demand) (i : ℕ) (x : Word w) : Prop :=
  ∃ a : Pool v.slots v.bits, Present v.data a t ∧ a.read i w = some x

theorem Held.edit (h : Held v t i x) (ho : positive [op]) (hi : op ≠ .drop i) :
    Held (Online.edit v op).1.2 (t.next op) i x := by
  obtain ⟨a,g,hx⟩ := h
  cases op with
  | drop j =>
    obtain ⟨_,_,e⟩ := g.image.retire_eq j
    exact ⟨step a (.drop j),⟨e.image,g.lengths.drop j,
      (congrArg Nat.succ e.frame.size).trans g.size⟩,
      (step_spec g.image.fits (.drop j)).2 i w x hx hi⟩
  | put u y =>
    have he := g.write_spec (le_max_left v.slots (t.gap+1)) (le_max_left v.bits (t.used+u))
      (Nat.lt_of_succ_le (le_max_right _ _)) (le_max_right _ _) ho.1 y
    obtain ⟨_,_,_,q,f,hq,hr⟩ := he
    obtain ⟨hj,hw,hl⟩ := hit hx
    have hn : i ≠ t.gap := by
      rw [g.lengths.gap]
      intro e
      have hz := (gap_spec a).2.1 (e ▸ hj)
      rw [e,hz] at hl
      omega
    simp only [Online.edit,g.image.gap_eq,g.image.tally_eq le_rfl,← g.lengths.gap,
      ← g.lengths.size]
    exact ⟨q,f,(hr i hn w).trans hx⟩

theorem Held.drive (h : Held v t i x) (ho : positive ops) (hi : Op.drop i ∉ ops) :
    Held (Online.drive v ops).1 (ops.foldl Demand.next t) i x := by
  induction ops generalizing v t with
  | nil => exact h
  | cons op ops ih =>
    obtain ⟨hx,hy,_⟩ := split_step (t := t) ho
    have hn : op ≠ Op.drop i := fun e => hi (List.mem_cons.mpr (Or.inl e.symm))
    exact ih (h.edit hx hn) hy (fun e => hi (List.mem_cons_of_mem _ e))

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
