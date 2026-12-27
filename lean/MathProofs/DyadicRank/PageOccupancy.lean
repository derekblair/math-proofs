import MathProofs.DyadicRank.PageRun

/-! The set of occupied words is for analysis only. It certifies
the register count and the two refusal paths on the encoded store. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open scoped Classical
open Route (Input)
variable {n m : ℕ} {s : Pages n m} {r : PageStore n m}

def occupiedPages (r : PageStore n m) : Finset (Fin m) :=
  Finset.univ.filter fun i => slot (r.read i) 0 ≠ none

theorem occupied_iff (r : PageStore n m) (i : Fin m) :
    i ∈ occupiedPages r ↔ slot (r.read i) 0 ≠ none := by
  simp only [occupiedPages,Finset.mem_filter,Finset.mem_univ,true_and]

theorem Backed.occupancy (h : Backed r s) : (occupiedPages r).card = r.cursor.val := by
  obtain ⟨xs,hx⟩ := h.sound
  have hc : occupiedPages r = xs.toFinsetᶜ := by
    ext i
    rw [occupied_iff,h.read,Finset.mem_compl,List.mem_toFinset]
    exact ⟨mt (hx.free i).mpr,mt (hx.free i).mp⟩
  have he := hx.stack.endAt
  rw [← h.stack] at he
  change r.cursor.val + xs.length = m at he
  rw [hc,Finset.card_compl,Fintype.card_fin,List.toFinset_card_of_nodup hx.distinct]
  omega

theorem Backed.refuse_full (h : Backed r s) (N : Input n) (p : ℕ) :
    r.claim N p = (none,r) ↔ (occupiedPages r).card = m := by
  rw [h.occupancy]
  constructor
  · intro he
    exact (h.refusal N p).mp (congrArg Prod.fst he)
  · intro he
    obtain ⟨xs,hx⟩ := h.sound
    have hz := hx.allBusy.mp (h.full.mpr he)
    subst xs
    rw [PageStore.claim,h.stack,hx.stack.empty]

theorem retire_idle (r : PageStore n m) (i : Fin m) :
    r.retire i = (false,r) ↔ i ∉ occupiedPages r := by
  cases ht : slot (r.read i) 0 with
  | none =>
    rw [PageStore.retire,(release_reject _ _).mpr ht]
    exact iff_of_true rfl (fun hi => (occupied_iff r i).mp hi ht)
  | some t =>
    have hi := (occupied_iff r i).mpr (by rw [ht]; simp)
    simp [PageStore.retire,release,ht,hi]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
