import MathProofs.DyadicRank.StoredRetainedNet

/-! The emitted net inherits the fast rectangle bound. A single cap on
stored widths suffices, even if the two ranks differ at every node. -/
noncomputable section
namespace DyadicRank.StoredRetained
open Finset StoredNet
open StoredJet (Site)
open StoredBuild (Carry Outside Accurate Stock)
open Route (Input)
variable {n p q b r D : ℕ} [Fact q.Prime]

set_option maxHeartbeats 2400000 in
theorem visit_store (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (hp : 3 ≤ p) (hD : 1 ≤ D)
    (N : Input n) (d : ℕ) (A : Hier.Store (Fin n) (ZMod q) d) (vs : List (Fin n)) (k : ℕ) (C : Carry n (Site n p))
    (hn : vs.Nodup) (hl : vs.length ≤ 2^d) (ha : Hier.Holds (Sparse.edge (ZMod q) N) d vs A)
    (hf : Hier.Fits r d A)
    (hk : k+(d+1)*r+1 ≤ D) (hc : Stock N (6*b+1) 2 C) :
    (assemble q b N d A vs k C).Valid (Coeff q) ∧
    (assemble q b N d A vs k C).cost ≤ 20*treePrice N p D b d vs ∧
    ∀ v : Site n p → Coeff q, Outside N v vs.toFinset k C →
      (assemble q b N d A vs k C).eval v () = rect (terms N v) vs.toFinset vs.toFinset := by
  induction d generalizing vs k C with
  | zero => exact tree_base (q := q) N b k vs C hp hD hl
  | succ d ih =>
    obtain ⟨hnl,hnr,hj⟩ := shores hn
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let a := literals (Site n p) b A.lr
    let c := literals (Site n p) b A.rl
    have ua (v : Site n p → Coeff q) : Accurate N v s t a := literals_spec hq ha.2.2.1 v
    have uc (v : Site n p → Coeff q) : Accurate N v t s c := literals_spec hq ha.2.2.2 v
    obtain ⟨al,af⟩ := literals_fit (Site n p) b A.lr
    obtain ⟨cl,cf⟩ := literals_fit (Site n p) b A.rl
    obtain ⟨hlk,hrk,hx,hy⟩ := StoredCut.widths (al.trans_le hf.1) (cl.trans_le hf.2.1) hk
    rw [pow_succ] at hl
    have hdl : (left vs).length ≤ 2^d := by simp only [left,List.length_take]; omega
    have hdr : (right vs).length ≤ 2^d := by simp only [right,List.length_drop]; omega
    obtain ⟨vl,bl,el⟩ := ih A.ll _ _ _ hnl hdl ha.1 hf.2.2.1 hlk (hc.child_ok t af)
    obtain ⟨vr,br,er⟩ := ih A.rr _ _ _ hnr hdr ha.2.1 hf.2.2.2 hrk (hc.child_ok s cf)
    obtain ⟨vx,bx,ex⟩ := cross_spec hq ho hp hx hj hc af ua
    obtain ⟨vy,byy,ey⟩ := cross_spec hq ho hp hy hj.symm hc cf uc
    rw [assemble]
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

end DyadicRank.StoredRetained
