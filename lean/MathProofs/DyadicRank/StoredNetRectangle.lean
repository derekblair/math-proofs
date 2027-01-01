import MathProofs.DyadicRank.StoredNetBank

/-! Connect the new body to the earlier directed kernel
specification. The stand-alone direct formula is only a reference. -/
noncomputable section
namespace DyadicRank.StoredNet
open Finset
open StoredJet (Site)
open StoredBuild (Col bank Fits readCols)
variable {q b n p R D : ℕ} [Fact q.Prime] {N : Route.Input n}

def rectangle (q : ℕ) [Fact q.Prime] (b : ℕ) (s t : Finset (Fin n))
    (a : Fin p → Col n (Site n p)) (R : ℕ) (hr : 1 ≤ R) : Net (Site n p) Unit :=
  (table (bank s t R a)).bind (body q b s t p R hr)

def crossPrice (N : Route.Input n) (s t : Finset (Fin n)) (p D b : ℕ) :=
  StoredFast.cross ((∑ x ∈ s, costRow N b p x)+(∑ y ∈ t, costRow N b p y))
    (s.card+t.card) p D b

set_option maxHeartbeats 1200000 in
theorem rectangle_spec (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0)
    (s t : Finset (Fin n)) (a : Fin p → Col n (Site n p))
    (ha : ∀ i, Fits (StoredCut.price N (6*b+1) 2) (a i)) (hp : 3 ≤ p) (hr : 1 ≤ R)
    (hd : R ≤ D) :
    (rectangle q b s t a R hr).Valid (Coeff q) ∧
    (rectangle q b s t a R hr).cost ≤ 20*crossPrice N s t p D b ∧
    ∀ (v : Site n p → Coeff q), (∀ i, (a i).length ≤ R) →
      (rectangle q b s t a R hr).eval v () =
      ∑ x ∈ s, ∑ y ∈ t, v (.inl false,x) * v (.inl true,y) *
        ∏ i, Hier.entry (readCols v (a i)) x y := by
  obtain ⟨hx,hl⟩ := bank_bound (q := q) s t a ha hd
  obtain ⟨hy,hc,he⟩ := body_spec hq ho s t hp hr
  refine ⟨hx.bind hy,?_,?_⟩
  · rw [rectangle,Net.bind_cost,crossPrice,StoredFast.cross,mul_add 20]
    exact Nat.add_le_add hl (hc.trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (scale_mono p hd)))))
  · intro v hw
    rewrite [rectangle,Net.bind_eval,he,← StoredBuild.rectangle_eq s t a v hw,
      StoredBuild.rectangle,StoredBuild.Block.eval,StoredBuild.body_eq]
    rfl

end DyadicRank.StoredNet
