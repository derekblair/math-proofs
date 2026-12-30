import MathProofs.DyadicRank.SlabActions
import MathProofs.DyadicRank.SlabBoot

/-! Command streams act on a single array. The word store and
the array of decoded heaps are witnesses in the proof only. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open Route (Input)
variable {n m k : ℕ} {orig a : Bank} {r : PageStore n m} {s : Pages n m}

def step (k : ℕ) (a : Bank) : PageOp n m → Bank
  | .put rows p => (claim m k a rows p).2
  | .drop i => (drop n k a i).2

def run (k : ℕ) (a : Bank) (ops : List (PageOp n m)) := ops.foldl (step k) a

theorem Mirror.run (h : Mirror k orig a r) (hr : Backed r s) (ops : List (PageOp n m)) :
    Mirror k orig (Slab.run k a ops) (r.run ops) := by
  induction ops generalizing a r s with
  | nil => exact h
  | cons op ops ih =>
    cases op with
    | put rows p => exact ih (h.claim rows p).2 (hr.claim rows p).2
    | drop i => exact ih (h.drop hr i).2 (hr.retire i).2

theorem Mirror.full (h : Mirror k orig a r) (hr : Backed r s) (N : Input n) (p : ℕ) :
    Slab.claim m k a N p = (none,a) ↔ (occupiedPages r).card = m := by
  rw [hr.occupancy]
  constructor
  · intro e
    exact (hr.refusal N p).mp ((h.claim N p).1.symm.trans (congrArg Prod.fst e))
  · intro e
    simp [Slab.claim,h.top_eq,e,nextId]

theorem Mirror.idle (h : Mirror k orig a r) (i : Fin m) :
    Slab.drop n k a i = (false,a) ↔ i ∉ occupiedPages r := by
  rw [Slab.drop,h.page_eq,occupied_iff]
  cases ht : slot (r.read i) 0 <;> simp [release,ht]

theorem reserve_run (hf : stop n m k ≤ a.size) (ops : List (PageOp n m)) :
    let b := run k (reserve n m k a).2 ops
    (reserve n m k a).1 = some (stop n m k) ∧ Window k (stop n m k) a b ∧
      ∃ (r : PageStore n m) (s : Pages n m), Mirror k a b r ∧ Backed r s ∧
        top n m k b = (occupiedPages r).card ∧
        ∀ (N : Input n) (p : ℕ), claim m k b N p = (none,b) ↔ top n m k b = m := by
  obtain ⟨r,s,_,_,hr,he,h⟩ := reserve_spec hf
  have hb := h.run hr ops
  have hu := hr.run ops
  have ht := hb.top_eq.trans hu.occupancy.symm
  refine ⟨he,hb.frame,_,_,hb,hu,ht,?_⟩
  intro N p
  exact (hb.full hu N p).trans (iff_of_eq (congrArg (· = m) ht.symm))

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
