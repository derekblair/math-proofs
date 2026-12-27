import MathProofs.DyadicRank.BitmapCapacity
import MathProofs.DyadicRank.BitmapLoad

/-! A plan limits simultaneous slots and the two lengths of each
query. It does not constrain release order or require any agreement
between the two orders of live intervals. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
open Reservation (request)
variable {n p : ℕ} {N : Input n}

structure Plan where
  slots : ℕ
  heads : ℕ
  data : ℕ

def Plan.H (P : Plan) := capacity P.slots P.heads
def Plan.A (P : Plan) := capacity P.slots P.data

def Within (P : Plan) (N : Input n) (p : ℕ) :=
  (eligible N p).card ≤ P.heads ∧ Packed.imageCount N p ≤ P.data

/-- A single plan for all positive arities at least q and walk
counts at most W. Both parameters are external upper/lower bounds. -/
theorem walks_within {q W : ℕ} (m : ℕ) (hq : 0 < q) (hp : q ≤ p) (hw : walks N ≤ W) :
    Within ⟨m,W/q,W⟩ N p := by
  have h := hq.trans_le hp
  obtain ⟨he,hu⟩ := Packed.counts_degree N h
  exact ⟨(Nat.le_div_iff_mul_le hq).mpr
    ((Nat.mul_le_mul_left _ hp).trans (((Nat.le_div_iff_mul_le h).mp he).trans hw)),hu.trans hw⟩

theorem zero_within (m : ℕ) (N : Input n) : Within ⟨m,n*n,0⟩ N 0 := by
  refine ⟨?_,by simp [Packed.imageCount]⟩
  simpa only [Fintype.card_prod,Fintype.card_fin] using Finset.card_le_univ (eligible N 0)

structure Ready (P : Plan) (a : Heap n) : Prop where
  valid : Valid a
  slots : a.book.size = P.slots
  heads : a.heads.size = P.H
  data : a.data.size = P.A
  live : ∀ i t, slot a i = some t →
    t.count.heads.val ≤ P.heads ∧ t.count.data.val ≤ P.data

variable {P : Plan} {a b : Heap n} {i : ℕ} {t : Ticket n}

theorem Ready.available (h : Ready P a) (hi : a.book[i]? = some none)
    (hw : Within P N p) : Available a i (request N p) := by
  rw [Available,(Pool.request_eq N p).1,(Pool.request_eq N p).2]
  refine ⟨hi,h.valid.headers.space hi hw.1 ?_ ?_,h.valid.images.space hi hw.2 ?_ ?_⟩
  · intro j s hs
    rw [(h.valid.lengths j s hs).heads]
    exact Nat.add_le_add_left (h.live j s hs).1 _
  · exact le_of_eq (by rw [h.slots,h.heads,Plan.H])
  · intro j s hs
    rw [(h.valid.lengths j s hs).data]
    exact Nat.add_le_add_left (h.live j s hs).2 _
  · exact le_of_eq (by rw [h.slots,h.data,Plan.A])

theorem Ready.place (h : Ready P a) (hw : Within P N p) (hp : Placed a b i t N p) :
    Ready P b := by
  refine ⟨hp.valid,hp.size.trans h.slots,hp.heads.trans h.heads,hp.data.trans h.data,?_⟩
  intro j s hs
  by_cases e : j = i
  · subst j
    rw [hp.reader.ticket] at hs
    have he := Option.some.inj hs
    subst s
    rw [hp.reader.count,(Pool.request_eq N p).1,(Pool.request_eq N p).2]
    exact hw
  · exact h.live j s ((hp.others j e).same.symm.trans hs)

theorem Ready.free (h : Ready P a) (hf : Freed a b i t) : Ready P b := by
  refine ⟨hf.valid,hf.size.trans h.slots,?_,?_,?_⟩
  · rw [hf.valid.left,hf.mem,← h.valid.left,h.heads]
  · rw [hf.valid.right,hf.mem,← h.valid.right,h.data]
  · intro j s hs
    by_cases e : j = i
    · subst j
      simp [slot,hf.empty] at hs
    exact h.live j s ((hf.others j e).same.symm.trans hs)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
