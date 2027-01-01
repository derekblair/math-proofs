import MathProofs.DyadicRank.StoredNetTree

/-! One visit generates both children and both orientations. The
induction bounds all three additions and all four constituent nets. -/
noncomputable section
namespace DyadicRank.StoredNet
open Finset
open StoredJet (Site)
open StoredBuild (Carry Outside Accurate Stock factors_eq factors_spec)
open Route (Input)
variable {n p q b r D : ℕ} [Fact q.Prime]

set_option maxHeartbeats 2400000 in
theorem visit (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (hp : 3 ≤ p) (hD : 1 ≤ D)
    (N : Input n) (d : ℕ) (vs : List (Fin n)) (k : ℕ) (C : Carry n (Site n p))
    (hn : vs.Nodup) (hl : vs.length ≤ 2^d) (ha : bounded (Sparse.host N) r d vs)
    (hk : k+(d+1)*r+1 ≤ D) (hc : Stock N (6*b+1) 2 C) :
    (tree q b N d vs k C).Valid (Coeff q) ∧
    (tree q b N d vs k C).cost ≤ 20*treePrice N p D b d vs ∧
    ∀ v : Site n p → Coeff q, Outside N v vs.toFinset k C →
      (tree q b N d vs k C).eval v () = rect (terms N v) vs.toFinset vs.toFinset := by
  induction d generalizing vs k C with
  | zero => exact tree_base N b k vs C hp hD hl
  | succ d ih =>
    obtain ⟨hnl,hnr,hj⟩ := shores hn
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let a := StoredBuild.factors (Site n p) q b N s t
    let c := StoredBuild.factors (Site n p) q b N t s
    have ua (v : Site n p → Coeff q) : Accurate N v s t a :=
      fun _ hx _ hy => factors_eq hq N s t v hx hy
    have uc (v : Site n p → Coeff q) : Accurate N v t s c :=
      fun _ hx _ hy => factors_eq hq N t s v hx hy
    obtain ⟨al,af⟩ := factors_spec (q := q) (Site n p) b N s t
    obtain ⟨cl,cf⟩ := factors_spec (q := q) (Site n p) b N t s
    obtain ⟨hi,hj',hal,har⟩ := Sparse.split_bounds ha
    obtain ⟨hlk,hrk,hx,hy⟩ := StoredCut.widths (al.trans hi) (cl.trans hj') hk
    rw [pow_succ] at hl
    have hdl : (left vs).length ≤ 2^d := by simp only [left,List.length_take]; omega
    have hdr : (right vs).length ≤ 2^d := by simp only [right,List.length_drop]; omega
    obtain ⟨vl,bl,el⟩ := ih _ _ _ hnl hdl hal hlk (hc.child_ok t af)
    obtain ⟨vr,br,er⟩ := ih _ _ _ hnr hdr har hrk (hc.child_ok s cf)
    obtain ⟨vx,bx,ex⟩ := cross_spec hq ho hp hx hj hc af ua
    obtain ⟨vy,byy,ey⟩ := cross_spec hq ho hp hy hj.symm hc cf uc
    rw [tree]
    refine ⟨plus_valid (plus_valid (plus_valid vl vr) vx) vy,?_,?_⟩
    · rw [plus_cost,plus_cost,plus_cost]
      have ht := price_step N b d vs hn hp hD
      dsimp only at ht
      have join {i j u v l m x y z : ℕ} (h : l+m+1+x+1+y+1 ≤ z)
          (hi : i ≤ 20*l) (hj : j ≤ 20*m) (hu : u ≤ 20*x) (hv : v ≤ 20*y) :
          i+j+5+u+5+v+5 ≤ 20*z := by omega
      exact join ht bl br bx byy
    · intro v he
      rw [Hier.partition vs] at he
      have her := he
      rw [union_comm] at her
      rw [plus_eval,plus_eval,plus_eval,StoredCut.split_rect _ vs hn,
        el v (he.descend hj (ua v)),er v (her.descend hj.symm (uc v)),
        ex v he,ey v her]

end DyadicRank.StoredNet
