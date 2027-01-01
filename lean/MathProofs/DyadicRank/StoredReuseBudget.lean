import MathProofs.DyadicRank.StoredReuseRound
import MathProofs.DyadicRank.StoredFastLoopSelect

/-! Per prime, allow one measured factor grid, one installation
and up to p! reuses of a fitted body. The grid is charged separately.
There is no assertion here that it generates the supplied body. -/
noncomputable section
namespace DyadicRank.StoredReuse.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit (Shape)
open StoredBit.Shape
open StoredBit.FastLoop (Rows volume generate)
open StoredBit.FastLoop.Pivot (observed pick pick_selects)
variable (s : Shape) (N : Rows) (d : (q : ℕ) → Round q) (b : Bank)

def perPrime (q : ℕ) :=
  StoredBit.FastLoop.fee s (generate s.n N (pick q)) + charge (d q) b s.machine.word

def coefficient (p : ℕ) := 172 + (1 + 6*p.factorial)*ledgerFactor p

def sized (Q r q : ℕ) :=
  observed s.n q N ≤ r ∧ fitsRound (d q) s.p.factorial ∧
    endPos (d q) ≤ StoredBit.words s.n s.e + s.ledger Q ∧ endPos (d q) ≤ s.cells

theorem prime_spec {Q r q : ℕ} (hp : 1 ≤ s.p) (hr : 1 ≤ r)
    (hn : s.n+1 ≤ Q) (he : s.e ≤ Q) (hx : r*s.e ≤ Q) (hy : r^2*s.n ≤ Q)
    (hv : volume N (List.range s.n) ≤ s.e) (hb : s.cells*s.machine.word ≤ b.size)
    (hq : q ∈ s.screened) (hs : sized s N d Q r q) :
    (run (d q) b s.machine.word).answers =
        (d q).inputs.map (reply (d q).body (d q).out (d q).sites) ∧
    endPos (d q)*s.machine.word < 2^s.machine.address ∧
    perPrime s N d b q ≤ coefficient s.p * Q * s.logSize^(s.p+2) := by
  obtain ⟨hm,hd,hc,hl⟩ := hs
  haveI : NeZero q := ⟨(s.screened_fit hq).1.ne_zero⟩
  obtain ⟨hw,hz⟩ := s.word_fit hq
  have hfit := Nat.mul_le_mul_right s.machine.word hl
  obtain ⟨ha,_,_,ht⟩ := run_spec (d q) b hw hd (hl.trans_lt hz) (hfit.trans hb)
  have hg := StoredBit.FastLoop.fee_le (pick_selects q) hr
    ((le_max_right 1 _).trans hm) hv hn he hx hy
  have := s.log_min
  have hg' := hg.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by omega) (show 3 ≤ s.p+2 by omega)))
  exact ⟨ha,hfit.trans_lt s.bit_cursor,(Nat.add_le_add hg'
    (ht.trans (Nat.mul_le_mul_left _ (hc.trans (s.ledger_le hn he))))).trans_eq
      (by unfold coefficient; ring)⟩

theorem budget_bits {Q r : ℕ} (hp : 1 ≤ s.p) (hr : 1 ≤ r)
    (hn : s.n+1 ≤ Q) (he : s.e ≤ Q) (hx : r*s.e ≤ Q) (hy : r^2*s.n ≤ Q)
    (hv : volume N (List.range s.n) ≤ s.e) (hb : s.cells*s.machine.word ≤ b.size)
    (hs : ∀ q ∈ s.screened, sized s N d Q r q) :
    ((PrimeTable.find 2 s.count).2 + (s.screened.map (perPrime s N d b)).sum) * s.tariff ≤
      (factor s.p (coefficient s.p) 0 * (600 * (16 * heapFactor s.p)^7)) *
        Q * s.logSize ^ (s.p+10) := by
  have h := s.budget_bits (perPrime s N d b) (fun _ _ => 0) (b := 0) hp
    (show 1 ≤ Q by omega)
    (fun q hq => (prime_spec s N d b hp hr hn he hx hy hv hb hq (hs q hq)).2.2)
    (fun _ _ _ _ _ => Nat.zero_le _)
  simpa [budget, rounds] using h

end DyadicRank.StoredReuse.Machine
