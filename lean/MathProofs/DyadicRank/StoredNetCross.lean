import MathProofs.DyadicRank.StoredNetRectangle
import MathProofs.DyadicRank.StoredBuildOutside

/-! Assemble the paths through both shores and the inherited
columns for each role. The diagonal is excluded by the cut. -/
noncomputable section
namespace DyadicRank.StoredNet
open Finset
open StoredJet (Site ends)
open StoredBuild (Carry Col Stock Outside Accurate Fits full sendOut sendIn BoundedRow sent)
open Sieve.Pinned (middleInputs)
open Route (Input)
variable {q b n p k D : ℕ} [Fact q.Prime] {N : Input n} {s t : Finset (Fin n)}
  {C : Carry n (Site n p)} {w : Col n (Site n p)}

def terms {K : Type} [CommRing K] (N : Input n) (v : Site n p → K) (x y : Fin n) :=
  ends v x y * ∏ i : Fin p, StoredBuild.walk N univ (fun a => v (.inr i,a)) x y

def cross (q : ℕ) [Fact q.Prime] (b : ℕ) (N : Input n) (s t : Finset (Fin n))
    (k : ℕ) (C : Carry n (Site n p)) (w : Col n (Site n p)) :=
  rectangle q b s t (fun i => full N s t C w (middleInputs n p i))
    (StoredCut.span k w.length) (Nat.succ_pos _)

set_option maxHeartbeats 1200000 in
theorem cross_spec (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (hp : 3 ≤ p)
    (hi : StoredCut.span k w.length ≤ D) (hj : Disjoint s t)
    (hc : Stock N (6*b+1) 2 C) (hw : Fits (fun _ => 6*b+1) w)
    (ha : ∀ v : Site n p → Coeff q, Accurate N v s t w) :
    (cross q b N s t k C w).Valid (Coeff q) ∧
    (cross q b N s t k C w).cost ≤ 20*crossPrice N s t p D b ∧
    ∀ v : Site n p → Coeff q, Outside N v (s ∪ t) k C →
      (cross q b N s t k C w).eval v () = rect (terms N v) s t := by
  let f := fun i => full N s t C w (middleInputs n p i)
  have hf (i : Fin p) : Fits (StoredCut.price N (6*b+1) 2) (f i) := by
    have hz : BoundedRow 2 (middleInputs n p i) := fun _ => ⟨True.intro,le_rfl⟩
    obtain ⟨hu,hv⟩ := sent N s t hz hw
    exact ((hc _ hz).append hu).append hv
  obtain ⟨hs,hl,he⟩ := rectangle_spec hq ho s t f hf hp (Nat.succ_pos _) hi
  refine ⟨hs,hl,?_⟩
  intro v h
  have hu (i : Fin p) : (f i).length ≤ StoredCut.span k w.length := by
    simp only [f,full,sendOut,sendIn,List.length_append,List.length_map,StoredCut.span]
    have := (h (middleInputs n p i)).1
    omega
  refine (he v hu).trans ?_
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have hn : x ≠ y := fun e => disjoint_left.mp hj hx (e ▸ hy)
  rw [terms,ends,ite_eq_left hn]
  exact congrArg (_ * ·) (prod_congr rfl fun i _ => h.across hj (ha v) (middleInputs n p i) hx hy)

end DyadicRank.StoredNet
