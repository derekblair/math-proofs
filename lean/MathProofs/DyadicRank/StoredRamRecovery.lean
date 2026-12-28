import MathProofs.DyadicRank.StoredRamFeed

/-! Screen the host denominator, run the shared program in each
selected characteristic, then close every signed CRT slot. -/
noncomputable section
namespace DyadicRank.StoredRam
open Radix
open WordSieve (bits wide bound)
open StoredJet (Bank Site Program divisor screen_fit screen_spec)
open StoredDag (program simple_sites)
open Sieve.Pinned (Rows circuit entry conversion tape_entry_bound)
variable {n p M : ℕ} {N : Fin n → List (Fin n)}

def profile (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M : ℕ) (w : Rows n p) (old : Bank n M p) :=
  let D := divisor o N
  let B := bound n M p
  let hd : 0 < D := Sparse.common_pos _ _ _
  let f := feed (bits n M p) M (program (circuit N p)) w
  let y := Joint.run (wide n M p) B f ()
    (certified σ D B hd) (screen_fit σ o N M p) (PrimeTape.Shift.supplied σ D B hd) old
  (y.1,(σ.run D (requests B)).2+y.2)

def budget (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M p H C : ℕ) :=
  let t := requests (bound n M p)
  let b := bits n M p
  (σ.run (divisor o N) t).2 + Joint.limit b (wide n M p) t H (conversion b M+C) ((2+p)*n)

set_option maxHeartbeats 1500000 in
theorem profile_spec (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j)) (old : Bank n M p) :
    let y := profile σ o N M w old
    let P := program (circuit N p)
    let b := bits n M p
    y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 ≤ budget σ o N M p (opening b P) (readCost b P) := by
  let P := program (circuit N p)
  let D := divisor o N
  let B := bound n M p
  let b := bits n M p
  have hd : 0 < D := Sparse.common_pos _ _ _
  obtain ⟨hc,hs,hk,hg⟩ := screen_spec σ o N M p
  have hb := screen_fit σ o N M p
  have hf (q : ℕ) (hq : q ∈ (σ.run D (requests B)).1) (hp : q.Prime) :
      Joint.Good (fun _ => True) (feed b M P w) (fun j => entry N w j.1 j.2)
        (opening b P) (conversion b M+readCost b P) ⟨q,hp⟩ := by
    letI : Fact q.Prime := ⟨hp⟩
    exact good (o := o) hn w hw ⟨q,hp⟩ (hg q hq) (hb q hq)
      (StoredDag.implements (o := o) hn (hg q hq) 0 p) (simple_sites N p)
  have h := Joint.run_spec (ok := fun _ : Unit => True) (w := ()) (f := feed b M P w)
    (H := opening b P) (C := conversion b M+readCost b P)
    (b := b) (k := wide n M p) (B := B) (z := fun j => entry N w j.1 j.2)
    trivial (tape_entry_bound o N hn w hm hw) hc hs hk (certified σ D B hd) hb
    (PrimeTape.Shift.supplied σ D B hd) hf old
  have hcard : Fintype.card (Site n p) = (2+p)*n := by
    simp only [Site,Sieve.Pinned.Role,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_bool,Fintype.card_fin]
  rw [hcard] at h
  exact ⟨h.1,Nat.add_le_add_left h.2 _⟩

end DyadicRank.StoredRam
