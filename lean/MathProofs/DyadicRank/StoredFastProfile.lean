import MathProofs.DyadicRank.StoredFastProgram
import MathProofs.DyadicRank.StoredFastScreen
import MathProofs.DyadicRank.StoredBatchRound

/-! One selected program per odd prime. The record slice starts
arbitrary and is reused across the entire signed reconstruction. -/
noncomputable section
namespace DyadicRank.StoredFast
open Radix
open MomentLocal (quota)
open StoredJet (Site Implements divisor)
open StoredRam (common each)
open StoredBatch.Packed (feed space surcharge)
open WordSieve (bound)
open Sieve.Pinned (Rows entry conversion tape_entry_bound)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p M L r b : ℕ} {N : Fin n → List (Fin n)}

theorem readyAt (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hl : quota n (Arena.entries N) r p * coefficient (depth o) p b ≤ L)
    (q : PrimeTape.Entry) (hq : q.val ≤ 2^b) (ho : (16 : ZMod q.val) ≠ 0)
    (hg : q.val.Coprime (divisor o N)) :
    let P := family o N L p q
    @Implements n p q.val ⟨q.property⟩ o N 0 P ∧ Tape.Ram.SimpleCode P.code ∧
      P.code.length ≤ L ∧ P.k+1 ≤ L := by
  obtain ⟨he,hs,hk⟩ := selected o hn hr hp ha hl q hq ho hg
  exact ⟨he,StoredDag.simple_compile _ hs,(StoredDag.compile_length (select o N L p q)).trans_le hk,
    (Nat.le_succ ((StoredDag.keys (select o N L p q)).card+1)).trans hk⟩

def profile (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M L : ℕ) (w : Rows n p) (d : Bank) (old : OddBank (oddDivisor o N) (bound n M p)) :=
  let D := oddDivisor o N
  let B := bound n M p
  let hd := odd_pos o N
  let y := Joint.run (oddWide D B) B (feed (oddBits D B) M L (family o N L p) w) d
    (certified σ D B hd) (odd_fit σ D B) (PrimeTape.Shift.supplied σ D B hd) old
  (y.1,(σ.run D (requests B)).2+y.2)

def oddLimit (σ : PrimeTable.Screening) (D n M p L : ℕ) :=
  let B := bound n M p
  let b := oddBits D B
  let t := requests B
  (σ.run D t).2 + Joint.limit b (oddWide D B) t (common n p b L+surcharge n p b L)
    (conversion b M+each n p b L) ((2+p)*n)

set_option maxHeartbeats 1500000 in
theorem profile_spec (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hl : quota n (Arena.entries N) r p *
      coefficient (depth o) p (oddBits (oddDivisor o N) (bound n M p)) ≤ L)
    (d : Bank) (hd : space n p (oddBits (oddDivisor o N) (bound n M p)) L ≤ d.size)
    (old : OddBank (oddDivisor o N) (bound n M p)) :
    let y := profile σ o N M L w d old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ oddLimit σ (oddDivisor o N) n M p L := by
  let D := oddDivisor o N
  let B := bound n M p
  let b := oddBits D B
  let P := family o N L p
  let ok := fun u : Bank => space n p b L ≤ u.size
  obtain ⟨hc,hs,hk,hg⟩ := odd_screen σ o N B
  have hb := odd_fit σ D B
  have hf (q : ℕ) (hq : q ∈ (σ.run D (requests B)).1) (hpr : q.Prime) :
      Joint.Good ok (feed b M L P w) (fun j => entry N w j.1 j.2)
        (common n p b L+surcharge n p b L) (conversion b M+each n p b L) ⟨q,hpr⟩ :=
    StoredBatch.Packed.good (o := o) (P := P) (R := 0) hn w hw ⟨q,hpr⟩ (hg q hq).1 (hb q hq)
      (readyAt o hn hr hp ha hl ⟨q,hpr⟩ (hb q hq) (hg q hq).2 (hg q hq).1)
  have h := Joint.run_spec (ok := ok) (w := d) (f := feed b M L P w)
    (H := common n p b L+surcharge n p b L) (C := conversion b M+each n p b L)
    (b := b) (k := oddWide D B) (B := B) (z := fun j => entry N w j.1 j.2)
    hd (tape_entry_bound o N hn w hm hw) hc hs hk (certified σ D B (odd_pos o N)) hb
    (PrimeTape.Shift.supplied σ D B (odd_pos o N)) hf old
  have hcard : Fintype.card (Site n p) = (2+p)*n := by
    simp only [Site,Sieve.Pinned.Role,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_bool,Fintype.card_fin]
  rw [hcard] at h
  exact ⟨h.1,Nat.add_le_add_left h.2 _⟩

end DyadicRank.StoredFast
