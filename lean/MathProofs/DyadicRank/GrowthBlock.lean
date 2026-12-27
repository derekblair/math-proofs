import MathProofs.DyadicRank.GrowthLedger

/-! An append never calls Array.push on the backing block. Initialize
the replacement with the incoming item, even for an empty old block.
The specification array describes just the live prefix. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Growth
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (before before_spec)
variable {α : Type} {D : ℕ}

structure Block (α : Type) (D : ℕ) where
  data : Array α
  cap : Word D
  meter : Meter

def start (α : Type) (D : ℕ) : Block α D := ⟨#[],narrow D 0,⟨0,0,0,0⟩⟩

structure Holds (b : Block α D) (xs : Array α) : Prop where
  size : b.data.size = b.cap.val
  live : xs.size ≤ b.cap.val
  bound : b.cap.val ≤ 2*xs.size
  stats : Exact b.meter b.cap.val
  read : ∀ t, t < xs.size → b.data[t]? = xs[t]?

theorem start_holds (α : Type) (D : ℕ) : Holds (start α D) #[] := by
  have hz : (start α D).cap.val = 0 := narrow_ok D 0 (by positivity)
  refine ⟨?_,?_,?_,?_,fun t ht => (Nat.not_lt_zero t ht).elim⟩
  · rw [hz]; rfl
  · rw [hz]; exact le_rfl
  · rw [hz]; exact le_rfl
  · rw [hz]; exact exact_zero

def replace (b : Block α D) (x : α) : Block α D :=
  let v := enlarge b.cap
  let u := relocate b.data b.cap (Array.replicate v.val x) b.meter.copies
  ⟨u.1,v,record b.meter b.cap.val v.val u.2⟩

def reserve (b : Block α D) (i : Word D) (x : α) :=
  if (before i b.cap).1 then b else replace b x

def store (b : Block α D) (i : Word D) (x : α) : Block α D :=
  let v := reserve b i x
  {v with data := v.data.setIfInBounds i.val x}

variable {b : Block α D} {xs : Array α}

theorem reserve_spec (h : Holds b xs) (i : Word D) (x : α) (hi : i.val = xs.size)
    (hf : xs.size+1 < 2^D) :
    let v := reserve b i x
    v.data.size = v.cap.val ∧ xs.size < v.cap.val ∧ v.cap.val ≤ 2*(xs.size+1) ∧
      Exact v.meter v.cap.val ∧ ∀ t, t < xs.size → v.data[t]? = xs[t]? := by
  simp only [reserve,before_spec,hi,decide_eq_true_eq]
  split
  · rename_i hs
    exact ⟨h.size,hs,h.bound.trans (by omega),h.stats,h.read⟩
  · rename_i hs
    have he := le_antisymm h.live (le_of_not_gt hs)
    have hv := enlarge_spec b.cap h.stats (by rw [← he]; exact hf)
    let dst := Array.replicate (enlarge b.cap).val x
    have hd : dst.size = (enlarge b.cap).val := by simp [dst]
    obtain ⟨hl,hm,hr⟩ := relocate_spec b.data b.cap.val b.cap dst b.meter.copies
      rfl h.size.ge (by rw [hd,hv]; omega)
    refine ⟨hl.trans hd,?_,?_,?_,?_⟩
    · change xs.size < (enlarge b.cap).val
      omega
    · change (enlarge b.cap).val ≤ 2*(xs.size+1)
      omega
    · change Exact (record b.meter b.cap.val (enlarge b.cap).val
        (relocate b.data b.cap dst b.meter.copies).2) (enlarge b.cap).val
      rw [hm,hv]
      exact h.stats.next
    · intro t ht
      exact (hr t).trans ((if_pos (ht.trans_eq he)).trans (h.read t ht))

theorem store_spec (h : Holds b xs) (i : Word D) (x : α) (hi : i.val = xs.size)
    (hf : xs.size+1 < 2^D) : Holds (store b i x) (xs.push x) := by
  obtain ⟨hl,hc,hu,hm,hr⟩ := reserve_spec h i x hi hf
  let v := reserve b i x
  have hd : xs.size < v.data.size := hc.trans_eq hl.symm
  refine ⟨?_,?_,?_,hm,?_⟩
  · simp only [store,Array.size_setIfInBounds,hl]
  · rw [Array.size_push]; exact hc
  · rw [Array.size_push]; exact hu
  · intro t ht
    rw [Array.size_push] at ht
    change (v.data.setIfInBounds i.val x)[t]? = _
    rw [hi,Array.getElem?_setIfInBounds,if_pos hd,Array.getElem?_push]
    by_cases he : t = xs.size
    · subst t
      simp
    · have hp : t < xs.size := by omega
      split_ifs <;> first | exact hr t hp | omega

end DyadicRank.Sieve.Pinned.Discovery.Growth
