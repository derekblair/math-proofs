import MathProofs.DyadicRank.StoredBatchRound

/-! One physical slice across all openings. The extra allowance
appears once per prime, irrespective of the number of outputs. -/
noncomputable section
namespace DyadicRank.StoredBatch.Packed
open Radix
open StoredJet (Family Site divisor screen_fit screen_spec)
open StoredRam (common each)
open WordSieve (bits wide bound)
open Sieve.Pinned (Rows entry conversion tape_entry_bound)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p M L R : ℕ} {N : Fin n → List (Fin n)}

def profile (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M L : ℕ) (P : Family n p) (w : Rows n p) (d : Bank) (old : StoredJet.Bank n M p) :=
  let D := divisor o N
  let B := bound n M p
  let hd : 0 < D := Sparse.common_pos _ _ _
  let y := Joint.run (wide n M p) B (feed (bits n M p) M L P w) d
    (certified σ D B hd) (screen_fit σ o N M p) (PrimeTape.Shift.supplied σ D B hd) old
  (y.1,(σ.run D (requests B)).2+y.2)

theorem overhead_eq (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M p L : ℕ) :
    let b := bits n M p
    StoredRam.budget σ o N M p (common n p b L+surcharge n p b L) (each n p b L) =
      StoredRam.limit σ o N M p L + requests (bound n M p)*surcharge n p b L := by
  dsimp only [StoredRam.limit,StoredRam.budget,Joint.limit]
  ring

set_option maxHeartbeats 1500000 in
theorem profile_spec (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    {P : Family n p} (hP : Ready σ o N M R L P)
    (d : Bank) (hd : space n p (bits n M p) L ≤ d.size) (old : StoredJet.Bank n M p) :
    let y := profile σ o N M L P w d old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ StoredRam.limit σ o N M p L +
      requests (bound n M p)*surcharge n p (bits n M p) L := by
  let D := divisor o N
  let B := bound n M p
  let b := bits n M p
  let ok := fun u : Bank => space n p b L ≤ u.size
  have hD : 0 < D := Sparse.common_pos _ _ _
  obtain ⟨hc,hs,hk,hg⟩ := screen_spec σ o N M p
  have hb := screen_fit σ o N M p
  have hf (q : ℕ) (hq : q ∈ (σ.run D (requests B)).1) (hp : q.Prime) :
      Joint.Good ok (feed b M L P w) (fun j => entry N w j.1 j.2)
        (common n p b L+surcharge n p b L) (conversion b M+each n p b L) ⟨q,hp⟩ :=
    good (o := o) (P := P) hn w hw ⟨q,hp⟩ (hg q hq) (hb q hq) (hP ⟨q,hp⟩ hq)
  have h := Joint.run_spec (ok := ok) (w := d) (f := feed b M L P w)
    (H := common n p b L+surcharge n p b L) (C := conversion b M+each n p b L)
    (b := b) (k := wide n M p) (B := B) (z := fun j => entry N w j.1 j.2)
    hd (tape_entry_bound o N hn w hm hw) hc hs hk (certified σ D B hD) hb
    (PrimeTape.Shift.supplied σ D B hD) hf old
  have hcard : Fintype.card (Site n p) = (2+p)*n := by
    simp only [Site,Sieve.Pinned.Role,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_bool,Fintype.card_fin]
  rw [hcard] at h
  exact ⟨h.1,(Nat.add_le_add_left h.2 _).trans_eq (overhead_eq σ o N M p L)⟩

end DyadicRank.StoredBatch.Packed
