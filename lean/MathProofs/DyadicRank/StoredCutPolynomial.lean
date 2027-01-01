import MathProofs.DyadicRank.StoredCutTree
import MathProofs.DyadicRank.StoredCutSieve

/-! Apply collision removal in the ring of functions. This constructs
one formula valid at every dual input, including simultaneous marks. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset StoredJet
open Sieve.Pinned (allowed term)
open scoped Classical
variable {n p b q : ℕ} {K : Type} [CommRing K]

def freeInputs (I K : Type) (i : I) : Scalar I K := fun x => x i

def leafSum (N : Fin n → List (Fin n)) (v : Site n p → K) (zs : List (Fin n → K)) :=
  ∑ x, ∑ y, ends v x y * independent (allowed N x y) zs

theorem leaf_rect (N : Fin n → List (Fin n)) (hn : ∀ x, x ∉ N x)
    {I : Type} (v : Site n p → Scalar I K) (zs : List (Fin n → Scalar I K)) :
    leafSum N v zs = rect (summand N (fun x => v (.inl false,x))
      (fun y => v (.inl true,y)) zs) univ univ := by
  have he (x y : Fin n) (z : Fin n → Scalar I K) :
      walk N univ z x y = ∑ a, restrictRow (allowed N x y) z a :=
    StoredJet.step N hn z x y
  simp only [leafSum,rect,summand,ends,independent,he]

def allowance (o : Order (Fin n)) (N : Fin n → List (Fin n)) (b p : ℕ) :=
  spend N (price N (4*b+1) (grow p 0)) p (depth o) o.vertices 0

def polynomial (N : Fin n → List (Fin n)) (p : ℕ) (K : Type) [CommRing K] :=
  let v := freeInputs (Site n p) K
  ∑ x, ∑ y, ∑ f : Fin p → Fin n, term N v x y f

theorem apply_poly (N : Fin n → List (Fin n)) (v : Site n p → K) :
    polynomial N p K v = ∑ x, ∑ y, ∑ f : Fin p → Fin n, term N v x y f := by
  simp only [polynomial,Finset.sum_apply]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun f _ => ?_
  unfold term
  split_ifs <;> simp [freeInputs,Finset.prod_apply]

set_option maxHeartbeats 1600000 in
theorem represent [Fact q.Prime] (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (hn : ∀ x, x ∉ N x) (hq : q ≤ 2^b) (hg : q.Coprime (divisor o N)) (p : ℕ) :
    Can ∅ ((allowance o N b p+1)*multiplier p) (polynomial N p (DualNumber (ZMod q))) := by
  let v := freeInputs (Site n p) (DualNumber (ZMod q))
  have hi (i : Site n p) : Can ∅ 0 (v i) := input _ _
  change Can ∅ _ (∑ x, ∑ y, ∑ f : Fin p → Fin n, term N v x y f)
  rw [← literal N v (leafSum N v) (fun _ => rfl)]
  refine StoredCut.eliminate (mids v) _ (fun i x => hi (.inr i,x))
    (le_refl (grow p 0)) ?_
  intro zs hl hz
  rw [leaf_rect N hn v zs,← o.covers]
  exact tree hq _ _ (fun x => hi (.inl false,x)) (fun y => hi (.inl true,y))
    zs hl hz (depth o) o.vertices 0 o.nodup (Nat.le_pow_clog (by decide) _) hg
    (by rw [o.covers]; exact top N _ _ zs)

end DyadicRank.StoredCut
