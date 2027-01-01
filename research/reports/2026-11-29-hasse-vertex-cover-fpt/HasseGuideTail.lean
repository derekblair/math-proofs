import HasseGuideTailDouble

/-! Close the width submission with one flat packet. No intermediate
exit is supplied by the sender. All three doublings and five drains
run on the file returned by the preceding operation. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxHeartbeats 2000000

variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {X Y T D C B A M : K} {v : File K} {m n x : ℕ}
  {l0 l1 l2 l3 l4 l5 l6 l7 l8 : L}

private theorem five_drains (d : DrainSite P eq D l3 l4) (c : DrainSite P eq C l4 l5)
    (b : DrainSite P eq B l5 l6) (a : DrainSite P eq A l6 l7) (base : DrainSite P eq M l7 l8)
    (ne : [D,C,B,A,M].Nodup) (px : 0 < x) (pm : 0 < m)
    (hd : read D v = unitMarks (x*x)) (hc : read C v = unitMarks x) (hb : read B v = unitMarks x)
    (ha : read A v = unitMarks (n+1)) (hm : read M v = unitMarks m) (stable : Stable v) :
    ∃ w, FlatPass P eq l3 l8 v w (drains [x*x,x,x,n+1,m]) := by
  nodup_ne ne
  obtain ⟨v4,p4,s4,f4⟩ := d.flat (Nat.mul_pos px px) hd stable
  have c4 : read C v4 = unitMarks x := by simp [*]
  obtain ⟨v5,p5,s5,f5⟩ := c.flat px c4 s4
  have b5 : read B v5 = unitMarks x := by simp [*]
  obtain ⟨v6,p6,s6,f6⟩ := b.flat px b5 s5
  have a6 : read A v6 = unitMarks (n+1) := by simp [*]
  obtain ⟨v7,p7,s7,f7⟩ := a.flat (Nat.succ_pos n) a6 s6
  have m7 : read M v7 = unitMarks m := by simp [*]
  obtain ⟨w,p8,_⟩ := base.flat pm m7 s7
  exact ⟨w,(((p4.append p5).append p6).append p7).append p8⟩

theorem tail_pass (r : DoubleAt P eq X Y T l0 l1) (s : DoubleAt P eq X Y T l1 l2)
    (t : DoubleAt P eq X Y T l2 l3)
    (d : DrainSite P eq D l3 l4) (c : DrainSite P eq C l4 l5) (b : DrainSite P eq B l5 l6)
    (a : DrainSite P eq A l6 l7) (base : DrainSite P eq M l7 l8)
    (ne : [X,Y,T,D,C,B,A,M].Nodup) (px : 0 < x) (pm : 0 < m)
    (hx : read X v = unitMarks (x*x*x)) (hy : read Y v = []) (ht : read T v = [])
    (hd : read D v = unitMarks (x*x)) (hc : read C v = unitMarks x) (hb : read B v = unitMarks x)
    (ha : read A v = unitMarks (n+1)) (hm : read M v = unitMarks m) (stable : Stable v) :
    ∃ w, FlatPass P eq l0 l8 v w
      (doubleRow (x*x*x) ++ doubleRow (2*(x*x*x)) ++ doubleRow (4*(x*x*x)) ++
        drains [x*x,x,x,n+1,m]) := by
  nodup_ne ne
  have keys : [X,Y,T].Nodup := by nodup_intro
  have cube := Nat.mul_pos (Nat.mul_pos px px) px
  obtain ⟨v1,p1,s1,f1⟩ := r.flat keys cube hx hy ht stable
  have x1 : read X v1 = unitMarks (2*(x*x*x)) := by rw [f1,ite_eq_left rfl]
  obtain ⟨v2,p2,s2,f2⟩ := s.flat keys (Nat.mul_pos (by decide : 0 < 2) cube) x1
    (by simp [*]) (by simp [*]) s1
  have x2 : read X v2 = unitMarks (4*(x*x*x)) := by
    rewrite [f2,ite_eq_left rfl,← Nat.mul_assoc]; rfl
  obtain ⟨v3,p3,s3,f3⟩ := t.flat keys (Nat.mul_pos (by decide : 0 < 4) cube) x2
    (by simp [*]) (by simp [*]) s2
  have rest (i : K) (h : i ≠ X) : read i v3 = read i v := by
    rw [f3,ite_eq_right h,f2,ite_eq_right h,f1,ite_eq_right h]
  obtain ⟨w,pass⟩ := five_drains d c b a base (by nodup_intro) px pm
    ((rest D (by assumption)).trans hd) ((rest C (by assumption)).trans hc)
    ((rest B (by assumption)).trans hb) ((rest A (by assumption)).trans ha)
    ((rest M (by assumption)).trans hm) s3
  exact ⟨w,((p1.append p2).append p3).append pass⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
