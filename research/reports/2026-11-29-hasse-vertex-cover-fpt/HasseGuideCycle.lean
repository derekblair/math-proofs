import HasseGuideShift

/-! Acceptance of the original cycle. The output is a specialization
of the reader's own prediction, including every untouched entry. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {X S Y Z T : K} {l j k r o : L} {v : File K} {m n : ℕ}

theorem stable_at (i : ℕ) (h : (namesOf v).Nodup) :
    Stable (mapFile (Span.fixAt i) v) := by
  have keys := names_map (Span.fixAt i) v
  refine ⟨?_,by rw [keys]; exact h⟩
  refine ordered_ext (by rw [names_map,keys]; exact h) (names_map _ _) ?_
  · intro k
    rw [read_mapFile,read_mapFile]
    generalize read k v = t
    induction t with
    | nil => rfl
    | cons p t ih =>
      change (p.1,(p.2.fixAt i).fixAt 0) :: liftTape (Span.fixAt 0) (liftTape (Span.fixAt i) t) =
        (p.1,p.2.fixAt i) :: liftTape (Span.fixAt i) t
      rw [ih]
      simp [Span.fixAt,Span.val]

theorem ProductSite.cycle (site : ProductSite P eq X S Y Z T l j k r o)
    (ne : [X,S,Y,Z,T].Nodup) (hn : 0 < n) (stable : Stable v)
    (d : OpenDeck X S Y Z T m n v) :
    ∃ u, readTile P eq l v ⟨strip 1 39 :: copy n,m+1⟩ (.cycle 5) = some (some l,u) ∧
      Stable u ∧ Deck X S Y Z T n (unitMarks 1) (unitMarks (m+2)) (unitMarks ((m+2)*n)) u ∧
      ∀ i, i ∉ [X,S,Y,Z,T] → read i u = read i v := by
  let w := turned X S Y Z T n (unitMarks (m+1)) (unitMarks (1+1)) (unitMarks (n+n)) v
  let line := predict v w
  have first := (site.fixed (x := m+1) ne hn d.source d.scratch d.counter d.saved d.dest).1
  have fam : Family X S Y Z T m n v line := predict_turn ne hn stable d
  have uniq : (namesOf line).Nodup := by rw [fam.order]; exact stable.2
  refine ⟨_,?_,stable_at (m+1) uniq,fam.end_deck hn,?_⟩
  · rw [readTile,first]
    change readCycle P eq l v line (strip 1 39 :: copy n) m = _
    rw [readCycle,ite_eq_left (fam.seed d stable hn),fam.shifted stable ne hn site]
    exact ite_eq_left ⟨site.testSame,rfl⟩
  · intro i hi
    rw [read_mapFile,fam.rest i hi]
    exact stable.parked i _ (by intro x; simp [Span.fixAt,Span.val])

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
