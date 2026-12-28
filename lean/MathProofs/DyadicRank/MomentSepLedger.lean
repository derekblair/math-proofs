import MathProofs.DyadicRank.MomentSepSeven

/-! Use separate estimates on the three supports. Any leaf
workspace may be reused once its answer is stored. -/
noncomputable section
namespace DyadicRank.MomentSep
open Batch (bits)
open MomentWire (answerBits)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p M : ℕ} {N : Input n} {S : Finset (Fin n)} {f : Flag n} {o : Order (Fin n)}

theorem seven_bill (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n)) (f : Flag n)
    (M : ℕ) (w : Rows n p) :
    bill (seven o N S f M w) = (seven o N S f M w).units *
      MomentFive.jointRate (bits n) (bits M) p + 6*(22*answerBits n M p) := rfl

theorem count {a l r : ℕ} (w : Rows n p)
    (ha : ∀ v : Rows n p, MomentFive.units o (star N S) M v ≤ a)
    (hl : ∀ v : Rows n p, MomentFive.units o (side N S f false) M v ≤ l)
    (hr : ∀ v : Rows n p, MomentFive.units o (side N S f true) M v ≤ r) :
    (seven o N S f M w).units ≤ 3*a+2*l+2*r := by
  have h : (seven o N S f M w).units ≤ (a+(l+r))+((l+a)+(r+a)) :=
    Nat.add_le_add
      (Nat.add_le_add (ha (box w (hub S) (hub S)))
        (Nat.add_le_add (hl (box w (hub S) (outer S f false))) (hr (box w (hub S) (outer S f true)))))
      (Nat.add_le_add
        (Nat.add_le_add (hl (box w (outer S f false) (inner S f false)))
          (ha (box w (outer S f false) (outer S f true))))
        (Nat.add_le_add (hr (box w (outer S f true) (inner S f true)))
          (ha (box w (outer S f true) (outer S f false)))))
  omega

theorem need_bound (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n)) (f : Flag n)
    (M : ℕ) (w : Rows n p) {C : ℕ}
    (ha : ∀ v : Rows n p, MomentFive.request o (star N S) M v ≤ C)
    (hs : ∀ b (v : Rows n p), MomentFive.request o (side N S f b) M v ≤ C) :
    (seven o N S f M w).need ≤ 3*answerBits n M p+C := by
  have hjoin {l r : Writer n M p} {d : ℕ} (hl : l.need ≤ d) (hr : r.need ≤ d) :
      (join l r).need ≤ answerBits n M p+d :=
    max_le (hl.trans (Nat.le_add_left _ _)) (Nat.add_le_add_left hr _)
  have ht (b : Bool) : (lateral o N S f M w b).need ≤ answerBits n M p+C := by
    unfold lateral
    apply hjoin
    · exact hs b _
    · exact ha _
  have hu : (central o N S f M w).need ≤ answerBits n M p+(answerBits n M p+C) := by
    unfold central
    apply hjoin
    · exact (ha _).trans (Nat.le_add_left _ _)
    · apply hjoin
      · exact hs false _
      · exact hs true _
  unfold seven
  exact (hjoin hu (hjoin (ht false) (ht true))).trans_eq (by omega)

end DyadicRank.MomentSep
