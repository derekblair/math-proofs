import HasseGuideCopy

/-! The flat tail uses two copies in opposite directions followed by
a drain. Each drain includes the last unsuccessful read, which takes
the machine to the next label even when the stack has just emptied. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch

variable {K L : Type} [DecidableEq K]

structure DrainSite (P : Program K L) (eq : MatchPC L) (X : K) (l j : L) : Prop where
  code : ∃ f : Option Bool → Code K L,
    P l = .take X f ∧ f (some true) = .jump l ∧ f none = .jump j
  same : eq.same l l = true

structure DoubleSite (P : Program K L) (eq : MatchPC L) (X Y T : K)
    (l a b c d j : L) : Prop where
  first : CopySite P eq X Y T l a b
  second : CopySite P eq Y X T b c d
  drop : DrainSite P eq Y d j

def DoubleAt (P : Program K L) (eq : MatchPC L) (X Y T : K) (l j : L) : Prop :=
  ∃ a b c d, DoubleSite P eq X Y T l a b c d j

variable {P : Program K L} {eq : MatchPC L} {X Y T : K}
  {l j : L} {v : File K} {n : ℕ}

theorem DrainSite.flat (site : DrainSite P eq X l j) (hn : 0 < n)
    (hx : read X v = unitMarks n) (stable : Stable v) :
    ∃ w, FlatPass P eq l j v w [strip n 7,strip 1 5] ∧ Stable w ∧
      ∀ i, read i w = if i = X then [] else read i v := by
  obtain ⟨f,code,go,stop⟩ := site.code
  have pop := read_drain (m := 0) code go site.same hn hx
  have endTest := read_miss (eq := eq) (m := 0) code stop (read_set X [] v)
  refine ⟨writeTape X [] (writeTape X [] v),?_,(stable.empty X).empty X,?_⟩
  · rewrite [FlatPass,List.foldl_cons,receive,pop,List.foldl_cons,receive,endTest]; rfl
  · intro i
    by_cases h : i = X
    · subst i
      rw [read_set,ite_eq_left rfl]
    · rw [strip_read_other h,strip_read_other h,ite_eq_right h]

theorem DoubleAt.flat (site : DoubleAt P eq X Y T l j)
    (ne : [X,Y,T].Nodup) (hn : 0 < n)
    (hx : read X v = unitMarks n) (hy : read Y v = []) (ht : read T v = [])
    (stable : Stable v) :
    ∃ w, FlatPass P eq l j v w (doubleRow n) ∧ Stable w ∧
      ∀ i, read i w = if i = X then unitMarks (2*n) else read i v := by
  obtain ⟨a,b,c,d,s⟩ := site
  obtain ⟨v1,p1,s1,f1⟩ := s.first.flat ne hn hx (y := 0) hy ht stable
  nodup_ne ne
  have y1 : read Y v1 = unitMarks n := by rw [f1,ite_eq_left rfl,Nat.add_zero]
  have x1 : read X v1 = unitMarks n := by rw [f1,ite_eq_right (show X ≠ Y by assumption),hx]
  have t1 : read T v1 = [] := by rw [f1,ite_eq_right (show T ≠ Y by assumption),ht]
  obtain ⟨v2,p2,s2,f2⟩ := s.second.flat (by nodup_intro) hn y1 x1 t1 s1
  have y2 : read Y v2 = unitMarks n := by rw [f2,ite_eq_right (show Y ≠ X by assumption),y1]
  obtain ⟨v3,p3,s3,f3⟩ := s.drop.flat hn y2 s2
  refine ⟨v3,(p1.append p2).append p3,s3,?_⟩
  intro i
  by_cases h : i = Y
  · subst i
    rw [f3,ite_eq_left rfl,ite_eq_right (show Y ≠ X by assumption),hy]
  · rw [f3,ite_eq_right h,f2,f1,ite_eq_right h,two_mul]

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
