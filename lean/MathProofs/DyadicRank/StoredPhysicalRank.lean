import MathProofs.DyadicRank.StoredPhysicalRun

/-! Uniform dispatch through addressed signed replies with numbering,
packed input and CRT slots. The logical preparation fees and the
separate candidate counts do not give unrestricted bit time. -/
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
open StoredChain (test admitted coefficient commonRate price)
open MomentLocal (quota)

def total (N : Route.Input n) (p M Q C j l r : ℕ) :=
  let e := Arena.entries N
  if test N = true ∨ StoredCover.load N ≤ Q then hitPrice n e M p Q C j l r
  else charge n M p Q C j l r (save n p (Q*C)) +
    (max Q (walks N)*StoredSynth.setupRate n p + price n e p Q)

set_option maxHeartbeats 2800000 in
theorem rank_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (hr : 1 ≤ ρ) (hp : 3 ≤ p) (hb : bounded (Sparse.host N) ρ (depth o) o.vertices)
    (d : Bank × Bank × Bank)
    (hd : StoredSource.ready n p (oddBits 2 (bound n M p))
      (quota n (Arena.entries N) ρ p * coefficient (depth o) p (oddBits 2 (bound n M p))) d)
    (r : ℕ) (scratch : Bank) (hs : r+(2+p)*n*oddWide 2 (bound n M p) ≤ scratch.size)
    (old : OddBank 2 (bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let B := bound n M p
    let Q := quota n (Arena.entries N) ρ p
    let C := coefficient (depth o) p (oddBits 2 B)
    let z := run N p M Q C l u d r scratch old j a
    reply N M w j a z ∧ z.2 + paid n p B ≤ total N p M Q C j l r := by
  let B := bound n M p
  let b := oddBits 2 B
  let Q := quota n (Arena.entries N) ρ p
  let C := coefficient (depth o) p b
  have hh : 0 < p := by omega
  obtain ⟨hq,he⟩ := MomentLocal.quota_base n (Arena.entries N) hr hp
  have iff_admit : (test N = true ∨ StoredCover.load N ≤ Q) ↔ admitted N Q :=
    or_congr (StoredChain.test_iff N) Iff.rfl
  dsimp only [total]
  by_cases h : test N = true ∨ StoredCover.load N ≤ Q
  · rw [ite_eq_left h]
    exact hit_spec (N := N) (M := M) (j := j) (Q := Q) (C := C) (l := l) (u := u)
      o hn w hm hw hi hh hq he (iff_admit.mp h)
      (le_max_left (commonRate p) (StoredFast.coefficient (depth o) p b)) d hd r scratch hs old a ha
  rw [ite_eq_right h,run,StoredChain.miss (mt iff_admit.mpr h)]
  have hl : Q * StoredFast.coefficient (depth o) p b ≤ Q*C :=
    Nat.mul_le_mul_left _ (le_max_right _ _)
  let P := StoredSynth.dispatch N p (Q*C)
  let g := changing b M (Q*C) P l u
  have hg : ∀ q : PrimeTape.Entry, q.val ≤ 2^b → (16 : ZMod q.val) ≠ 0 →
      Joint.Good (StoredSource.ready n p b (Q*C)) g (fun i => entry N w i.1 i.2)
        (overhead l n M p b (Q*C) (save n p (Q*C))) (query l n M p b (Q*C)) q := by
    intro q ht ho
    exact changing_good (N := N) (P := P) (L := Q*C) (b := b) w hw hi q ht
      (StoredSynth.dispatch_ready o hn hr hp hb hl q ht ho)
  have out := deliver (N := N) (M := M) (j := j) (Q := Q) (ok := StoredSource.ready n p b (Q*C))
    o hn w hm hw C l (save n p (Q*C)) ((Nat.le_succ n).trans hq) g d hd hg
    r scratch hs old a ha
  have ht := StoredSynth.prepare_bound (N := N) hh
    (hq.trans (le_max_left Q (walks N))) (he.trans (le_max_left _ _)) (le_max_right _ _)
  have result := append_reply out.1 out.2 (Nat.add_le_add ht (StoredChain.setup_bound N p hq he))
  exact result

end DyadicRank.StoredPhysical
