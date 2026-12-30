import MathProofs.DyadicRank.StoredPadFamily
import MathProofs.DyadicRank.StoredFastProgram

/-! A single visit on the original coordinate rows gives an
independent formula. No collision multiplier occurs in its price. -/
noncomputable section
namespace DyadicRank.StoredPad
open Finset
open StoredJet (Site ends mids restrictRow independent)
open StoredCut (freeInputs leafSum Can grow)
open MomentLocal (quota)
variable {n p r q b : ℕ} {N : Route.Input n}

def freePoly (N : Route.Input n) (p : ℕ) (K : Type) [CommRing K] :=
  let v := freeInputs (Site n p) K
  leafSum N v (List.ofFn (mids v))

theorem freePoly_eq {K : Type} [CommRing K] (N : Route.Input n) (v : Site n p → K) :
    freePoly N p K v = StoredBuild.freeTerm N v := by
  let u := freeInputs (Site n p) K
  have he (x y : Fin n) : ends u x y v = ends v x y := by
    by_cases h : x = y <;> simp [ends,h,u,freeInputs]
  have hm (s : Finset (Fin n)) (i : Fin p) (a : Fin n) :
      restrictRow s (mids u i) a v = restrictRow s (fun x => v (.inr i,x)) a := by
    by_cases h : a ∈ s <;> simp [restrictRow,h,mids,u,freeInputs]
  rw [StoredBuild.free_eq]
  change leafSum N u (List.ofFn (mids u)) v = _
  simp only [leafSum,independent,List.map_ofFn,Function.comp_apply,Fin.prod_ofFn,
    Finset.sum_apply,Pi.mul_apply,Finset.prod_apply,he,hm]

set_option maxHeartbeats 1800000 in
theorem free_can [Fact q.Prime] (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) :
    Can ∅ (quota n (Arena.entries N) r p * StoredFast.factor (depth o) p b)
      (freePoly N p (DualNumber (ZMod q))) := by
  let v := freeInputs (Site n p) (DualNumber (ZMod q))
  let zs := List.ofFn (mids v)
  have hi (i : Site n p) : Can ∅ 0 (v i) := StoredCut.input _ _
  have hz : ∀ z ∈ zs, ∀ x, Can ∅ (grow p 0) (z x) := by
    intro z h x
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact (hi (.inr i,x)).raise (Nat.zero_le _)
  have hl : zs.length ≤ p := (List.length_ofFn (f := mids v)).le
  have hd : 0+(depth o+1)*r+1 ≤ (depth o+2)*r := by rw [Nat.succ_mul (depth o+1)]; omega
  change Can ∅ _ (leafSum N v zs)
  rw [StoredCut.leaf_rect N hn v zs,← o.covers]
  have ht := StoredFast.visit hq ho (by omega : 1 ≤ (depth o+2)*r) hp
    (fun x => v (.inl false,x)) (fun y => v (.inl true,y))
    (fun x => hi (.inl false,x)) (fun y => hi (.inl true,y))
    zs hl hz (depth o) o.vertices 0 o.nodup (Nat.le_pow_clog (by decide) _) ha hd
    (by rw [o.covers]; exact StoredCut.top N _ _ zs)
  apply ht.raise
  rw [o.covers,Arena.length_eq]
  exact StoredFast.root_bound o N b hr hp

end DyadicRank.StoredPad
