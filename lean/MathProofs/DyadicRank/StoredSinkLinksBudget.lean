import MathProofs.DyadicRank.StoredSinkLinksWord

/-! Pay a uniform local arithmetic reserve per map application on
top of the measured source writer. This does not include supplying
the maps or navigating the compiler data structures. -/
noncomputable section
namespace DyadicRank.StoredSink.Links
open Route (Input)
open StoredJet (Program)
open MomentLocal (quota)
open StoredNet (coefficient)
open Radix.PrimeTape (Entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b r L : ℕ} {N : Input n}

theorem plus_size (P Q : Program n p) (hl : (StoredPad.plus P Q).k+1 ≤ L) :
    0+P.k ≤ (StoredPad.plus P Q).k ∧ 1+Q.k ≤ (StoredPad.plus P Q).k ∧
    P.k+1 ≤ L ∧ Q.k+1 ≤ L := by
  dsimp only [StoredPad.plus] at hl ⊢
  omega

theorem minus_size (P : Program n p) (hl : (StoredPad.minus P).k+1 ≤ L) :
    0+P.k ≤ (StoredPad.minus P).k ∧ P.k+1 ≤ L := by
  dsimp only [StoredPad.minus] at hl ⊢
  omega

def reserve (n p L : ℕ) := price n p L + layers p * (L*3) * rate (n+n) p L

theorem budget (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (q : Entry)
    (hq : q.val ≤ 2^b) (ho : (16 : ZMod q.val) ≠ 0) (d : Bank) :
    let L := quota n (Arena.entries N) r p * coefficient n p b
    let u := wrapped o N p b L q d
    u.cost + (count o N p b q).2 * rate (n+n) p L ≤ reserve n p L := by
  intro L u
  obtain ⟨⟨_,_,hl,hk⟩,_⟩ := StoredNet.generate_spec o hn hr hp ha q hq ho
  have ht : u.cost ≤ price n p L := by
    dsimp only [u]
    rw [wrapped_eq,(prepare_eq _ hl hk d).2.2]
    exact fee_le _ hl hk
  have hc := count_bound o N p b q
  unfold Bound at hc
  rw [count_eq] at hc
  have hs := hc.trans (Nat.mul_le_mul_left _ ((labels_le _).trans (Nat.mul_le_mul_right 3 hl)))
  exact Nat.add_le_add ht (Nat.mul_le_mul_right _ hs)

end DyadicRank.StoredSink.Links
