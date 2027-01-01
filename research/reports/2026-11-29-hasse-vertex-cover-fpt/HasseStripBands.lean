import HasseStripTest

/-! Read a whole unary tape at once. The first pop supplies the
capacity of the producer's band. The strict reader checks the same
span even when the destination has a different height in every row. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxHeartbeats 1500000

variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {l : L} {v : File K} {m n : ℕ} {X T Y : K} {f : Option Bool → Code K L}

private theorem marks_pull (m : ℕ) (hn : 0 < n) :
    pull m ⟨n,0⟩ (unitMarks n) = some (some true,[]) := by
  simp [unitMarks,hn.ne',pull,Span.sub,Span.empty,Span.val]

private theorem marks_first (m : ℕ) (hn : 0 < n) :
    ∃ r, pull m Span.one (unitMarks n) = some (some true,r) := by
  by_cases h : n = 1
  · subst n
    exact ⟨[],marks_pull m hn⟩
  · let rest := (Span.mk n 0).sub Span.one
    have live : rest.empty m ≠ true := by
      intro bad
      simp only [Span.empty,decide_eq_true_eq] at bad
      have zero : (n : ℤ) - 1 = 0 := bad.1
      omega
    have pos : rest.positive m = true := by
      simp only [rest,Span.sub,Span.one,Span.positive,Span.val,decide_eq_true_eq,
        sub_zero,mul_zero,add_zero]
      omega
    refine ⟨[(true,rest)],?_⟩
    rw [unitMarks,ite_eq_right hn.ne',pull]
    dsimp only
    rw [ite_eq_right live,ite_eq_left pos]

private theorem repeated {ds : Path K} {u w : File K}
    (same : eq.same l l = true) (hn : 0 < n) (cap : capacity v ds = ⟨n,0⟩)
    (first : issue m Span.one (P l) v = some (some l,u,ds))
    (whole : issue m ⟨n,0⟩ (P l) v = some (some l,w,ds)) :
    band P eq m l v = some (some l,w,strip n (word ds)) := by
  have pos : (Span.mk n 0).positive m = true := by simp [Span.positive,Span.val,hn]
  have full := (compiledIssue_eq P l m ⟨n,0⟩ v (Span.pos pos (Nat.zero_le m))).trans whole
  have ret : Replay.Batch.back eq l (some l) = true := same
  by_cases one : n = 1
  · subst n
    rw [band,show compiledIssue P l m Span.one v = some (some l,w,ds) from full]
    dsimp only
    rewrite [cap]; rfl
  · have long : 1 < (n : ℤ) := by omega
    have start := (compiledIssue_eq P l m Span.one v (by decide)).trans first
    have ok : many P eq m l v ⟨n,0⟩ = some (some l,w,strip n (word ds)) := by
      rw [many,ite_eq_left pos,full]
      exact ite_eq_left ret
    rw [band,start]
    dsimp only
    rewrite [cap,ite_eq_left (And.intro long ret),ok]; rfl

private theorem fork_issue {a : Span} {r : Tape} (code : P l = .take X f)
    (go : f (some true) = .put T true (.put Y true (.jump l))) (ne : [X,T,Y].Nodup)
    (hx : pull m a (read X v) = some (some true,r)) (ht : read T v = []) :
    issue m a (P l) v = some (some l,
      writeTape Y (push m a true (read Y v)) (writeTape T [(true,a)] (writeTape X r v)),
      [(X,2),(T,4),(Y,4)]) := by
  nodup_ne ne
  rw [code,issue,hx]
  change prepend a X 2 (issue m a (f (some true)) (writeTape X r v)) = _
  rw [go,issue,issue,issue]
  simp [strip_read_other,prepend,push,*]

theorem band_fork (code : P l = .take X f)
    (go : f (some true) = .put T true (.put Y true (.jump l)))
    (same : eq.same l l = true) (ne : [X,T,Y].Nodup) (hn : 0 < n)
    (hx : read X v = unitMarks n) (ht : read T v = []) :
    band P eq m l v = some (some l,
      writeTape Y (push m ⟨n,0⟩ true (read Y v))
        (writeTape T (unitMarks n) (writeTape X [] v)),strip n 199) := by
  obtain ⟨r,hr⟩ := marks_first m hn
  have first := fork_issue code go ne (v := v) (r := r) (m := m) (a := Span.one)
    (by rw [hx,hr]) ht
  have cap : capacity v [(X,2),(T,4),(Y,4)] = ⟨n,0⟩ := by
    simp only [capacity,List.filterMap_cons,List.filterMap_nil,hx,unitMarks,ite_eq_right hn.ne']; rfl
  have full := fork_issue code go ne (v := v) (r := []) (m := m) (a := ⟨n,0⟩)
    (by rw [hx,marks_pull m hn]) ht
  rw [unitMarks,ite_eq_right hn.ne']
  exact repeated same hn cap first full

theorem read_fork (code : P l = .take X f)
    (go : f (some true) = .put T true (.put Y true (.jump l)))
    (same : eq.same l l = true) (ne : [X,T,Y].Nodup) (hn : 0 < n)
    (hx : read X v = unitMarks n) (ht : read T v = []) :
    readBand P eq m l v (strip n 199) = some (some l,
      writeTape Y (push m ⟨n,0⟩ true (read Y v))
        (writeTape T (unitMarks n) (writeTape X [] v))) :=
  read_produced_band (band_fork (m := m) code go same ne hn hx ht)

private theorem move_issue {a : Span} {r : Tape} (code : P l = .take X f)
    (go : f (some true) = .put Y true (.jump l)) (ne : X ≠ Y)
    (hx : pull m a (read X v) = some (some true,r)) (hy : read Y v = []) :
    issue m a (P l) v =
      some (some l,writeTape Y [(true,a)] (writeTape X r v),[(X,2),(Y,4)]) := by
  rw [code,issue,hx]
  change prepend a X 2 (issue m a (f (some true)) (writeTape X r v)) = _
  rw [go,issue,issue,strip_read_other ne.symm,hy]
  simp [prepend,push,ne]

theorem band_move (code : P l = .take X f)
    (go : f (some true) = .put Y true (.jump l))
    (same : eq.same l l = true) (ne : X ≠ Y) (hn : 0 < n)
    (hx : read X v = unitMarks n) (hy : read Y v = []) :
    band P eq m l v = some (some l,writeTape Y (unitMarks n) (writeTape X [] v),strip n 39) := by
  obtain ⟨r,hr⟩ := marks_first m hn
  have first := move_issue code go ne (v := v) (r := r) (m := m) (a := Span.one)
    (by rw [hx,hr]) hy
  have cap : capacity v [(X,2),(Y,4)] = ⟨n,0⟩ := by
    simp only [capacity,List.filterMap_cons,List.filterMap_nil,hx,unitMarks,ite_eq_right hn.ne']; rfl
  have full := move_issue code go ne (v := v) (r := []) (m := m) (a := ⟨n,0⟩)
    (by rw [hx,marks_pull m hn]) hy
  rw [unitMarks,ite_eq_right hn.ne']
  exact repeated same hn cap first full

theorem read_move (code : P l = .take X f)
    (go : f (some true) = .put Y true (.jump l))
    (same : eq.same l l = true) (ne : X ≠ Y) (hn : 0 < n)
    (hx : read X v = unitMarks n) (hy : read Y v = []) :
    readBand P eq m l v (strip n 39) = some (some l,writeTape Y (unitMarks n) (writeTape X [] v)) :=
  read_produced_band (band_move (m := m) code go same ne hn hx hy)

theorem read_drain (code : P l = .take X f) (go : f (some true) = .jump l)
    (same : eq.same l l = true) (hn : 0 < n) (hx : read X v = unitMarks n) :
    readBand P eq m l v (strip n 7) = some (some l,writeTape X [] v) := by
  have pos : (Span.mk n 0).positive m = true := by simp [Span.positive,Span.val,hn]
  have full : compiledIssue P l m ⟨n,0⟩ v = some (some l,writeTape X [] v,[(X,2)]) := by
    rw [compiledIssue_eq P l m ⟨n,0⟩ v (Span.pos pos (Nat.zero_le m)),code,issue,hx,marks_pull m hn]
    change prepend ⟨n,0⟩ X 2 (issue m ⟨n,0⟩ (f (some true)) (writeTape X [] v)) = _
    rw [go,issue]
    simp [prepend]
  exact accept_band (eq := eq) pos full (.inr same)

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
