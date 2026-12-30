import MathProofs.DyadicRank.StoredPhysicalDeliver

/-! Number and save one common program. The CRT feed has access to
the saved image, the number of gates and the suffix size only. -/
noncomputable section
namespace DyadicRank.StoredPhysical
open Radix
open Batch (bits)
open StoredJet (Site Program Family)
open StoredFast (oddBits oddWide OddBank)
open StoredTraffic (Image premium rebate)
open StoredCover (reply)
open StoredBias (credit)
open WordSieve (bound)
open Sieve.Pinned (Rows entry tape_entry_bound walks)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p M Q j l C ρ : ℕ} {N : Route.Input n} {u : Bank}

def shared (M L : ℕ) (P : Program n p) (l : ℕ) (u : Bank) (d : Bank × Bank × Bank)
    (r : ℕ) (scratch : Bank) (old : OddBank 2 (bound n M p)) (j : ℕ) (a : Bank) :=
  let B := bound n M p
  let y := StoredNumber.prepare L P d.1
  let g := feed n p (oddBits 2 B) M L (P.code.length+1) P.k l u y.1
  let z := StoredTraffic.odd B r scratch g d.2 old j a
  (z.1,z.2+y.2)

theorem append_fee {x c f z h : ℕ} (hv : x+c ≤ z) (hf : f ≤ h) :
    (x+f)+c ≤ z+h := by omega

/-- A preparation fee changes only the second component of the result. -/
theorem append_reply {w : Rows n p} {a : Bank} {z : Bank × ℕ} {c t f h : ℕ}
    (hz : reply N M w j a z) (ht : z.2 + c ≤ t) (hf : f ≤ h) :
    reply N M w j a (z.1,z.2+f) ∧ z.2+f+c ≤ t+h :=
  ⟨hz,append_fee ht hf⟩

set_option maxHeartbeats 2400000 in
theorem shared_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (C : ℕ) (hQ : n ≤ Q) (P : Program n p) (hP : ∀ q, Valid N (Q*C) q P)
    (d : Bank × Bank × Bank) (hd : StoredSource.ready n p (oddBits 2 (bound n M p)) (Q*C) d)
    (r : ℕ) (scratch : Bank) (hs : r+(2+p)*n*oddWide 2 (bound n M p) ≤ scratch.size)
    (old : OddBank 2 (bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let z := shared M (Q*C) P l u d r scratch old j a
    reply N M w j a z ∧
      z.2 + paid n p (bound n M p) ≤ charge n M p Q C j l r 0 + save n p (Q*C) := by
  let b := oddBits 2 (bound n M p)
  let src := (StoredNumber.prepare (Q*C) P d.1).1
  obtain ⟨_,hs',hc⟩ := prepare_spec P (hP 3).2.2.1 (hP 3).2.2.2 d.1 hd.1
  let g := feed n p b M (Q*C) (P.code.length+1) P.k l u src
  have hg : ∀ q : PrimeTape.Entry, q.val ≤ 2^b → (16 : ZMod q.val) ≠ 0 →
      Joint.Good (StoredFile.ready n p b (Q*C)) g (fun i => entry N w i.1 i.2)
        (overhead l n M p b (Q*C) 0) (query l n M p b (Q*C)) q := by
    intro q hq _
    unfold overhead
    rewrite [Nat.add_zero]
    exact good (N := N) (P := P) (L := Q*C) (b := b) (src := src) w hw hi hs' q hq (hP q.val)
  have out := deliver (N := N) (Q := Q) (j := j) (M := M)
    (ok := StoredFile.ready n p b (Q*C)) o hn w hm hw C l 0 hQ g d.2 hd.2 hg
    r scratch hs old a ha
  obtain ⟨hz,ht⟩ := out
  have result := append_reply hz ht hc
  exact result

end DyadicRank.StoredPhysical
