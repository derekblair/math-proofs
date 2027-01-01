import HasseGuideDeck

/-! The predictor is a zip of lists, with no lookup by key.
The first row has already touched all five tapes. The counter,
saved marks and output therefore line up, as do all parked stacks. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {K : Type} [DecidableEq K] {X S Y Z T : K} {v line : File K} {m n : ℕ}

def ramp (a b : ℤ) : Tape := [(true,⟨a,b⟩)]

abbrev OpenDeck (X S Y Z T : K) (m n : ℕ) (v : File K) :=
  Deck X S Y Z T n (unitMarks (m+2)) (unitMarks 1) (unitMarks n) v

structure Family (X S Y Z T : K) (m n : ℕ) (v line : File K) : Prop where
  order : namesOf line = namesOf v
  tapes : Deck X S Y Z T n (ramp (m+2 : ℤ) (-1)) (ramp 1 1) (ramp n n) line
  rest : ∀ i, i ∉ [X,S,Y,Z,T] → read i line = read i v

theorem Stable.tape (h : Stable v) (i : K) :
    liftTape (Span.fixAt 0) (read i v) = read i v := by
  rw [← read_mapFile,h.1]

theorem Stable.parked (h : Stable v) (i : K) (g : Span → Span)
    (zero : ∀ x, g ⟨x,0⟩ = ⟨x,0⟩) : liftTape g (read i v) = read i v := by
  conv_lhs => rw [← h.tape i]
  have same (t : Tape) :
      liftTape g (liftTape (Span.fixAt 0) t) = liftTape (Span.fixAt 0) t := by
    induction t with
    | nil => rfl
    | cons a t ih =>
      change (a.1,g (a.2.fixAt 0)) :: liftTape g (liftTape (Span.fixAt 0) t) =
        (a.1,a.2.fixAt 0) :: liftTape (Span.fixAt 0) t
      rw [ih,show g (a.2.fixAt 0) = a.2.fixAt 0 from zero _]
  exact (same _).trans (h.tape i)

theorem predict_turn (ne : [X,S,Y,Z,T].Nodup) (hn : 0 < n) (stable : Stable v)
    (d : OpenDeck X S Y Z T m n v) :
    let w := turned X S Y Z T n (unitMarks (m+1)) (unitMarks (1+1)) (unitMarks (n+n)) v
    Family X S Y Z T m n v (predict v w) := by
  let w := turned X S Y Z T n (unitMarks (m+1)) (unitMarks (1+1)) (unitMarks (n+n)) v
  have e : Deck X S Y Z T n (unitMarks (m+1)) (unitMarks (1+1)) (unitMarks (n+n)) w :=
    deck_turn ne _ _ _ _ _
  have order : namesOf v = namesOf w := (d.order _ _ _).symm
  have keys := names_predict order
  refine ⟨keys,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i mem
    rw [keys]
    exact d.installed i mem
  · rw [read_predict order,d.counter,e.counter]
    simp [unitMarks,difference,ramp] <;> ring
  · rewrite [read_predict order,d.saved,e.saved]; rfl
  · rw [read_predict order,d.source,e.source,difference_self,marks_fixed]
  · rw [read_predict order,d.dest,e.dest]
    have nz : n+n ≠ 0 := by omega
    simp [unitMarks,hn.ne',nz,difference,ramp]
  · rewrite [read_predict order,d.scratch,e.scratch]; rfl
  · intro i outside
    have same : read i w = read i v := turn_other _ _ _ _ _ outside
    rw [read_predict order,same,difference_self,stable.tape]

theorem Family.seed (h : Family X S Y Z T m n v line) (d : OpenDeck X S Y Z T m n v)
    (stable : Stable v) (hn : 0 < n) : mapFile (Span.fixAt 0) line = v := by
  have start : OpenDeck X S Y Z T m n (mapFile (Span.fixAt 0) line) := by
    have eq := h.tapes.map (Span.fixAt 0) (marks_fixed _)
    simpa [OpenDeck,liftTape,Span.fixAt,Span.val,ramp,unitMarks,hn.ne'] using eq
  have keys := (names_map (Span.fixAt 0) line).trans h.order
  refine ordered_ext (by rw [keys]; exact stable.2) keys ?_
  apply start.agree d
  intro i hi
  rw [read_mapFile,h.rest i hi,stable.tape]

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
