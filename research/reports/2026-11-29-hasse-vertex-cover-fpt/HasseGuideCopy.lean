import HasseStripBands
import HasseGuideFile

/-! The same four bands serve for first-return search and for checking
the affine row. Only the destination can carry a varying slope. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxHeartbeats 2000000

variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {X Y T : K} {l j k : L} {v w u : File K} {n y : ℕ}

def FlatPass (P : Program K L) (eq : MatchPC L) (l j : L) (v w : File K) (bs : Row) : Prop :=
  bs.foldl (receive P eq 0) (some (some l,v)) = some (some j,w)

theorem FlatPass.append {bs cs : Row} (p : FlatPass P eq l j v w bs)
    (q : FlatPass P eq j k w u cs) : FlatPass P eq l k v u (bs ++ cs) := by
  unfold FlatPass at *
  rw [List.foldl_append,p,q]

structure CopySite (P : Program K L) (eq : MatchPC L) (X Y T : K) (l j k : L) : Prop where
  fork : ∃ f : Option Bool → Code K L, P l = .take X f ∧
    f (some true) = .put T true (.put Y true (.jump l)) ∧ f none = .jump j
  move : ∃ g : Option Bool → Code K L, P j = .take T g ∧
    g (some true) = .put X true (.jump j) ∧ g none = .jump k
  same : eq.same l l = true
  restore : eq.same j j = true

def copied (X Y T : K) (n : ℕ) (out : Tape) (v : File K) : File K :=
  let a := writeTape Y out (writeTape T (unitMarks n) (writeTape X [] v))
  let b := writeTape X [] a
  writeTape T [] (writeTape X (unitMarks n) (writeTape T [] b))

theorem CopySite.four (s : CopySite P eq X Y T l j k) (ne : [X,Y,T].Nodup)
    (hn : 0 < n) (hx : read X v = unitMarks n) (ht : read T v = []) (m : ℕ) :
    let out := push m ⟨n,0⟩ true (read Y v)
    ∃ a b c, band P eq m l v = some (some l,a,strip n 199) ∧
      band P eq m l a = some (some j,b,strip 1 5) ∧
      band P eq m j b = some (some j,c,strip n 39) ∧
      band P eq m j c = some (some k,copied X Y T n out v,strip 1 5) := by
  obtain ⟨f,code,go,stop⟩ := s.fork
  obtain ⟨g,back,move,done⟩ := s.move
  nodup_ne ne
  let a := writeTape Y (push m ⟨n,0⟩ true (read Y v))
    (writeTape T (unitMarks n) (writeTape X [] v))
  let b := writeTape X [] a
  let c := writeTape X (unitMarks n) (writeTape T [] b)
  refine ⟨a,b,c,band_fork code go s.same (by nodup_intro) hn hx ht,
    band_miss code stop ?_,band_move back move s.restore (by assumption) hn ?_ ?_,
    band_miss back done ?_⟩
  all_goals simp [a,b,c,strip_read_other,read_set,*]

theorem CopySite.row (s : CopySite P eq X Y T l j k) (ne : [X,Y,T].Nodup)
    (hn : 0 < n) (hx : read X v = unitMarks n) (ht : read T v = []) (m : ℕ) :
    (copy n).foldl (receive P eq m) (some (some l,v)) =
      some (some k,copied X Y T n (push m ⟨n,0⟩ true (read Y v)) v) := by
  obtain ⟨a,b,c,r,t,z,d⟩ := s.four ne hn hx ht m
  have step {i : L} {p q : File K} {o : L} {e : Band}
      (h : band P eq m i p = some (some o,q,e)) :
      receive P eq m (some (some i,p)) e = some (some o,q) := read_produced_band h
  rw [copy,List.foldl_cons,step r,List.foldl_cons,step t,List.foldl_cons,step z,
    List.foldl_cons,step d,List.foldl_nil]

theorem marks_fixed (n : ℕ) : liftTape (Span.fixAt 0) (unitMarks n) = unitMarks n := by
  by_cases h : n = 0 <;> simp [unitMarks,h,liftTape,Span.fixAt,Span.val]

theorem Stable.marks (h : Stable v) (k : K) (n : ℕ) :
    Stable (writeTape k (unitMarks n) v) := h.set k _ (marks_fixed n)

theorem Stable.empty (h : Stable v) (k : K) : Stable (writeTape k [] v) := h.set k _ rfl

theorem Stable.copyOut (h : Stable v) (X Y T : K) (n y : ℕ) :
    Stable (copied X Y T n (unitMarks y) v) :=
  ((((((h.empty X).marks T n).marks Y y).empty X).empty T).marks X n).empty T

theorem push_marks (m : ℕ) (hn : 0 < n) (y : ℕ) :
    push m ⟨n,0⟩ true (unitMarks y) = unitMarks (n+y) := by
  have add : n+y ≠ 0 := by omega
  by_cases h : y = 0
  · subst y
    simp [unitMarks,hn.ne',push]
  · have pos : 0 < y := by omega
    simp [unitMarks,h,add,push,Span.positive,Span.val,Span.add,pos]

theorem CopySite.flat (s : CopySite P eq X Y T l j k) (ne : [X,Y,T].Nodup)
    (hn : 0 < n) (hx : read X v = unitMarks n) (hy : read Y v = unitMarks y)
    (ht : read T v = []) (stable : Stable v) :
    ∃ w, FlatPass P eq l k v w (copy n) ∧ Stable w ∧
      ∀ i, read i w = if i = Y then unitMarks (n+y) else read i v := by
  have pass := s.row ne hn hx ht 0
  rw [hy,push_marks 0 hn] at pass
  refine ⟨_,pass,stable.copyOut _ _ _ _ _,?_⟩
  nodup_ne ne
  intro i
  by_cases a : i = X
  · subst i
    simp [copied,strip_read_other,read_set,*]
  by_cases b : i = T
  · subst i
    simp [copied,strip_read_other,read_set,*]
  by_cases c : i = Y
  · subst i
    simp [copied,strip_read_other,read_set,*]
  · simp [copied,strip_read_other,*]

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
