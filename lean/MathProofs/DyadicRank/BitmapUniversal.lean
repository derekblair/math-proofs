import MathProofs.DyadicRank.BitmapService

/-! One slot of each order bound fits the existing ports for
every host, including the empty type. This plan can be reused
across arbitrary changes of arity and graph on the same vertices. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
variable {n p : ℕ} {a b : Heap n} {P : Plan} {N : Input n}

def universal (n : ℕ) : Plan := ⟨1,n*n,n*n*n⟩

theorem universal_ports (n : ℕ) : Ports n (universal n) := by
  simpa [Ports,universal,Plan.H,Plan.A,capacity] using Packed.order_fit n

theorem universal_within (N : Input n) (p : ℕ) : Within (universal n) N p :=
  Packed.counts_order N p

theorem start_ready (h : Ports n P) (hm : 0 < P.slots) :
    ∃ a, provision n P = some (a,setupFee n P) ∧ Ready P a ∧ ¬ Full a := by
  obtain ⟨a,he,ha,hv⟩ := provision_spec h
  exact ⟨a,he,ha,fun hf => hf 0 (hv 0 hm)⟩

theorem Returned.not_full (hr : Returned a b) (hf : ¬ Full a) : ¬ Full b := by
  intro h
  apply hf
  intro j
  have he := h j
  rw [hr.book] at he
  exact he

def freshQuery (P : Plan) (σ : PrimeTable.Screening) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  (provision n P).bind fun z =>
    (runQuery z.1 σ N M w old).1.map (Reservation.pay z.2)

theorem freshQuery_spec (h : Ports n P) (hs : 0 < P.slots) (hq : Within P N p)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    ∃ y, freshQuery P σ N M w old = some y ∧
      y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 + reservationSaving N p ≤ reservationLimit σ N M p + P.fee n + setupFee n P := by
  obtain ⟨a,he,ha,hf⟩ := start_ready h hs
  obtain ⟨y,_,hy,_,_,hv,hc⟩ := runQuery_spec ha hq hf σ o hn M w hm hw old
  refine ⟨Reservation.pay (setupFee n P) y,?_,hv,?_⟩
  · simp [freshQuery,he,hy]
  · change y.2 + setupFee n P + _ ≤ _
    rw [Nat.add_right_comm]
    exact Nat.add_le_add_right hc _

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
