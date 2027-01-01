import MathProofs.DyadicRank.StoredBuildOutside
import MathProofs.DyadicRank.StoredCutPolynomial

/-! The constructor uses the count of actual modular pivots.
No rational rank calculation or matching of bases across fields occurs. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset Tape.Formula
open Route (Input)
open StoredJet (Site ends)
variable {K : Type} [CommRing K] {n p k : ℕ} {N : Input n} {v : Site n p → K}
  {s t : Finset (Fin n)} {C : Carry n (Site n p)} {w : Col n (Site n p)}

def pairs (N : Input n) (v : Site n p → K) (zs : List (Row n (Site n p))) (x y : Fin n) :=
  ends v x y * ∏ i : Fin zs.length, walk N univ (fun a => value v (zs.get i a)) x y

theorem cross_eq (zs : List (Row n (Site n p))) (h : Outside N v (s ∪ t) k C)
    (hj : Disjoint s t) (ha : Accurate N v s t w) :
    Block.eval v (cross N s t zs k C w) = rect (pairs N v zs) s t := by
  have hl (i : Fin zs.length) : (full N s t C w (zs.get i)).length ≤
      StoredCut.span k w.length := by
    simp only [full,sendOut,sendIn,List.length_append,List.length_map,StoredCut.span]
    have := (h (zs.get i)).1
    omega
  rw [cross,rectangle_eq _ _ _ v hl,rect]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have hn : x ≠ y := fun e => disjoint_left.mp hj hx (e ▸ hy)
  rw [pairs,ends,ite_eq_left hn]
  exact congrArg₂ (· * ·) rfl (prod_congr rfl fun i _ => h.across hj ha (zs.get i) hx hy)

theorem pairs_eq (hn : ∀ x, x ∉ N x) (v : Site n p → K) (zs : List (Row n (Site n p))) :
    rect (pairs N v zs) univ univ =
      StoredCut.leafSum N v (zs.map fun z x => value v (z x)) := by
  have he (x y : Fin n) (z : Row n (Site n p)) :
      walk N univ (fun a => value v (z a)) x y =
        ∑ a, StoredJet.restrictRow (Sieve.Pinned.allowed N x y) (fun i => value v (z i)) a :=
    StoredJet.step N hn _ x y
  unfold rect StoredCut.leafSum
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [pairs,← Fin.prod_ofFn]
  simp only [StoredJet.independent,List.map_map,Function.comp_def]
  let f := fun z : Row n (Site n p) => walk N univ (fun a => value v (z a)) x y
  have hp : List.ofFn (fun i => f (zs.get i)) = zs.map f := by
    simpa only [List.ofFn_get,Function.comp_def] using
      (List.map_ofFn (f := zs.get) (g := f)).symm
  unfold f at hp
  rw [hp]
  simp only [he]

end DyadicRank.StoredBuild
