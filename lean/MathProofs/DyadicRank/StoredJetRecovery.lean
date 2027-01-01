import MathProofs.DyadicRank.StoredJetScreen

/-! The code may depend on the prime. Correctness and length are
required only on the selected primes. Code generation, the host
divisor and physical register access are outside this meter. -/
noncomputable section
namespace DyadicRank.StoredJet
open Sieve.Pinned (Rows entry pointLimit tape_entry_bound)
open Radix
open WordSieve (bits wide bound)
variable {n p M L R : ℕ} {N : Fin n → List (Fin n)}

abbrev Bank (n M p : ℕ) := Arena.Word (bits n M p * requests (bound n M p))

def profile (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M : ℕ) (P : Family n p) (w : Rows n p) (old : Bank n M p) :=
  let D := divisor o N
  let B := bound n M p
  let hd : 0 < D := Sparse.common_pos _ _ _
  let y := Joint.run (wide n M p) B (feed (bits n M p) M P w) ()
    (certified σ D B hd) (screen_fit σ o N M p) (PrimeTape.Shift.supplied σ D B hd) old
  (y.1,(σ.run D (requests B)).2+y.2)

def limit (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M p L : ℕ) :=
  let t := requests (bound n M p)
  let b := bits n M p
  (σ.run (divisor o N) t).2 + Joint.limit b (wide n M p) t
    (L*(3*Tape.Words.price b)) (pointLimit b M) ((2+p)*n)

def Ready (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M R L : ℕ) (P : Family n p) :=
  ∀ q : PrimeTape.Entry, q.val ∈ (σ.run (divisor o N) (requests (bound n M p))).1 →
    @Implements n p q.val ⟨q.property⟩ o N R (P q) ∧ (P q).code.length ≤ L

set_option maxHeartbeats 1500000 in
theorem profile_spec (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    {P : Family n p} (hP : Ready σ o N M R L P) (old : Bank n M p) :
    let y := profile σ o N M P w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 ≤ limit σ o N M p L := by
  let D := divisor o N
  let B := bound n M p
  let b := bits n M p
  have hd : 0 < D := Sparse.common_pos _ _ _
  obtain ⟨hc,hs,hk,hg⟩ := screen_spec σ o N M p
  have hb := screen_fit σ o N M p
  have h := Joint.run_spec (ok := fun _ : Unit => True) (w := ()) (f := feed b M P w)
    (H := L*(3*Tape.Words.price b)) (C := pointLimit b M)
    (b := b) (k := wide n M p) (B := B) (z := fun j => entry N w j.1 j.2)
    trivial (tape_entry_bound o N hn w hm hw) hc hs hk (certified σ D B hd) hb
    (PrimeTape.Shift.supplied σ D B hd) (fun q hq hp =>
      good (P := P) hn w hw ⟨q,hp⟩ (hg q hq) (hb q hq)
        (hP ⟨q,hp⟩ hq).1 (hP ⟨q,hp⟩ hq).2) old
  have hcard : Fintype.card (Site n p) = (2+p)*n := by
    simp only [Site,Sieve.Pinned.Role,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_bool,Fintype.card_fin]
  rw [hcard] at h
  exact ⟨h.1,Nat.add_le_add_left h.2 _⟩

end DyadicRank.StoredJet
