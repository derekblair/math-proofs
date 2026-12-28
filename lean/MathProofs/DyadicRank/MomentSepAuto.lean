import MathProofs.DyadicRank.MomentSepPrice

/-! The automatic writer needs no supplied separator, colour,
cut ranks or estimates of the number of labels. -/
noncomputable section
namespace DyadicRank.MomentSep
open Batch (bits)
open MomentDuo (Spec)
open MomentTrial (base)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M z : ℕ} {N : Input n} {o : Order (Fin n)} {w : Rows n p}

def coefficient (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n)) (M : ℕ) (w : Rows n p) :=
  max (base N) (winner o N S M w).units

def rate (h i u p : ℕ) := fixedRate h i u p + MomentFive.jointRate h u p

def Priced (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n))
    (M : ℕ) (w : Rows n p) (s : Cells) (z : ℕ) :=
  let v := winner o N S M w
  Spec N M w s v.need v.reach (z*rate (bits n) (bits (Arena.entries N)) (bits M) p)
    (execute o N S M w s)

theorem priced {S : Finset (Fin n)} (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (hz : coefficient o N S M w ≤ z) (s : Cells) :
    Priced o N S M w s z := by
  obtain ⟨hl,hr⟩ := max_le_iff.mp hz
  obtain ⟨ha,hb,hc⟩ := exact_run o hn S hm hw hp s
  refine ⟨ha,hb,hc.trans ((Nat.add_le_add_left (best_bill o N S M w) _).trans ?_)⟩
  rw [Nat.add_comm ((winner o N S M w).units * _),← Nat.add_assoc,rate,Nat.mul_add z]
  exact Nat.add_le_add ((fixed_le N S M p).trans (Nat.mul_le_mul_right _ hl))
    (Nat.mul_le_mul_right _ hr)

theorem no_loss (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n)) (M : ℕ) (w : Rows n p) :
    coefficient o N S M w ≤ MomentFive.units o N M w := by
  rw [coefficient,winner,best,pick_units]
  exact max_le (Nat.le_add_right _ _) (min_le_left _ _)

theorem automatic (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (s : Cells) :
    Priced o N (hubs N) M w s (MomentFive.units o N M w) :=
  priced hn hm hw hp (no_loss o N (hubs N) M w) s

theorem tail (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (s : Cells)
    (hs : (winner o N (hubs N) M w).need ≤ s.length) :
    ∃ a, (execute o N (hubs N) M w s).1 = some a ∧
      MomentReuse.Keeps (winner o N (hubs N) M w).need s a.tape := by
  have ht := (winner_good o hn (hubs N) hm hw (by omega)).1
  obtain ⟨a,ha,_,_,_,hk⟩ := (automatic o hn hm hw hp s).2.1 hs
  exact ⟨a,ha,hk.size,fun j hj => hk.tail j (ht.trans hj)⟩

end DyadicRank.MomentSep
