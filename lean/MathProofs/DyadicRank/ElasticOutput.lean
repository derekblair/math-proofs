import MathProofs.DyadicRank.ElasticClaim
import MathProofs.DyadicRank.PageOutput

/-! The caller retains the handle, local bill and initialization
charge returned by claim. Start the separate prime register at zero. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
open Sieve.Pinned.Discovery.Bitmap
open Sieve.Pinned.Discovery.Bitmap.Elastic (Store)
open Sieve.Pinned.Discovery.Reservation (pay)
variable {n p : ℕ} {s : Store (pageWidth n)}

def sendElastic (s : Store (pageWidth n)) (i : ℕ) (σ : PrimeTable.Screening)
    (M : ℕ) (w : Rows n p) (bill : ℕ × ℕ) (fee : ℕ) :=
  let v := s.meterRead i
  let d := s.meterRetire i
  let y := v.1.bind fun x => resume (decodePage n x) 0 σ M w (Arena.narrow _ 0) bill
  ((y.map (pay (fee+v.2+d.2))).map (sendProfile M),d.1.2)

theorem sendElastic_spec (h : s.Fits)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (ops : List (Elastic.Op (pageWidth n))) (hi : Elastic.Op.drop s.next ∉ ops) :
    let q := Elastic.claim s N p
    let b := Elastic.run q.2 ops
    let fee := setupFee n (universal n)+s.insertCost
    q.1 = some (s.next,fees N p,fee) ∧
      ∃ z d, sendElastic b s.next σ M w (fees N p) fee = (some z,d) ∧
        readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
        z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
          (fee+(1+pageWidth n)+2) + sendFee (outputBits n M p+1) ((2+p)*n) ∧
        d.Fits ∧ d.live = b.live.erase s.next ∧
        ∀ j, j ≠ s.next → d.read j = b.read j := by
  let b := Elastic.run (Elastic.claim s N p).2 ops
  let fee := setupFee n (universal n)+s.insertCost
  let extra := fee+(1+pageWidth n)+2
  let old : InitialBank (WordSieve.bound n M p) := Arena.narrow _ 0
  obtain ⟨hb,a,t,he,ha,hr,hl,hd⟩ := Elastic.suspended h N p ops hi
  change b.read s.next = some (encodePage a) at he
  have hne : b.read s.next ≠ none := by rw [he]; simp
  obtain ⟨y,hy,hc⟩ := hr.balance σ M w old
  obtain ⟨hv,hu⟩ := reservation_bound σ o N hn M w hm hw old hc
  rw [page_charge ha hr hl hd] at hu
  have hp : (pay extra y).2 + reservationSaving N p ≤
      reservationLimit σ N M p + pageFee N p + extra := by
    change y.2 + extra + _ ≤ _
    rw [Nat.add_right_comm]
    exact Nat.add_le_add_right hu _
  obtain ⟨hz,hs,hf⟩ := sendProfile_spec o N hn w hm hw (pay extra y) _ _ ⟨hv,hp⟩
  obtain ⟨ht,_,_,hk,_⟩ := Elastic.retire_spec hb s.next
  refine ⟨(Elastic.claim_spec h N p).1,sendProfile M (pay extra y),(b.retire s.next).2,
    ?_,hz,hs,hf,ht,Elastic.retire_live hb _,hk⟩
  obtain ⟨hv',hd'⟩ := Elastic.meters b s.next
  rw [ite_eq_left hne] at hv' hd'
  rw [he] at hv'
  change sendElastic b s.next σ M w (fees N p) fee = _
  simp only [sendElastic,hv',hd']
  change (((resume (decodePage n (encodePage a)) 0 σ M w old (fees N p)).map
    (pay extra)).map (sendProfile M),(b.retire s.next).2) = _
  simp only [decodePage_encode ha,hy,Option.map_some]

end DyadicRank.Cache.Slots.Deferred.Direct
