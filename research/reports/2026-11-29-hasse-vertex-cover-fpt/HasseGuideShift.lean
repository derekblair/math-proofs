import HasseGuideLine

/-! The middle rows leave one counter mark for the final flat
packet. This makes both endpoint inequalities in the pull strict. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {X S Y Z T : K} {l j k r o : L} {v : File K} {m n : ℕ} {line : File K}

private theorem next_marks (n : ℕ) :
    liftTape Span.next (unitMarks n) = unitMarks n := by
  by_cases h : n = 0 <;> simp [unitMarks,h,liftTape,Span.next]

private theorem pull_ramp (m : ℕ) :
    pull m Span.one (ramp (m+2 : ℤ) (-1)) =
      some (some true,liftTape Span.next (ramp (m+2 : ℤ) (-1))) := by
  let a : Span := ⟨(m : ℤ)+2,-1⟩
  have pos : (a.sub Span.one).positive m = true := by
    simp [a,Span.sub,Span.one,Span.positive,Span.val] <;> omega
  have live : ¬ (a.sub Span.one).empty m = true := by
    intro bad
    have first := Span.pos pos (Nat.zero_le m)
    have second := Span.zero bad (Nat.zero_le m)
    omega
  have next : a.sub Span.one = a.next := by
    simp [a,Span.one,Span.sub,Span.next,sub_eq_add_neg]
  change pull m Span.one [(true,a)] = some (some true,[(true,a.next)])
  rw [pull]
  dsimp only
  rw [ite_eq_right live,ite_eq_left pos,next]

private theorem push_ramp (m : ℕ) (hn : 0 < n) :
    push m ⟨n,0⟩ true (ramp n n) = liftTape Span.next (ramp n n) := by
  have pos : 0 < (n : ℤ) + (m : ℤ)*n := by positivity
  simp [ramp,push,liftTape,Span.positive,Span.val,Span.add,Span.next,hn,pos]

theorem Family.shifted (h : Family X S Y Z T m n v line) (stable : Stable v)
    (ne : [X,S,Y,Z,T].Nodup) (hn : 0 < n)
    (site : ProductSite P eq X S Y Z T l j k r o) :
    (strip 1 39 :: copy n).foldl (receive P eq m) (some (some l,line)) =
      some (some l,mapFile Span.next line) := by
  let a := liftTape Span.next (ramp (m+2 : ℤ) (-1))
  let b := liftTape Span.next (ramp 1 1)
  let c := liftTape Span.next (ramp n n)
  have pa : pull m Span.one (read X line) = some (some true,a) := by
    rw [h.tapes.counter]; exact pull_ramp m
  have pb : push m Span.one true (read S line) = b := by
    rw [h.tapes.saved]
    exact push_ramp m (Nat.zero_lt_succ 0)
  have pc : push m ⟨n,0⟩ true (read Z line) = c := by
    rw [h.tapes.dest]; exact push_ramp m hn
  have row := (site.turn ne hn h.tapes.source h.tapes.scratch pa pb pc).2
  let u := turned X S Y Z T n a b c line
  have order : namesOf u = namesOf line := h.tapes.order _ _ _
  have uniq : (namesOf u).Nodup := by rw [order,h.order]; exact stable.2
  have out : u = mapFile Span.next line := by
    apply ordered_ext uniq (order.trans (names_map _ _).symm)
    apply (deck_turn ne n a b c line).agree (h.tapes.map _ (next_marks n))
    intro i hi
    rw [turn_other _ _ _ _ _ hi,read_mapFile,h.rest i hi]
    exact (stable.parked i Span.next (by intro x; simp [Span.next])).symm
  rw [← out]
  exact row

theorem Family.end_deck (h : Family X S Y Z T m n v line) (hn : 0 < n) :
    Deck X S Y Z T n (unitMarks 1) (unitMarks (m+2)) (unitMarks ((m+2)*n))
      (mapFile (Span.fixAt (m+1)) line) := by
  have same : liftTape (Span.fixAt (m+1)) (unitMarks n) = unitMarks n := by
    simp [unitMarks,hn.ne',liftTape,Span.fixAt,Span.val]
  have a : liftTape (Span.fixAt (m+1)) (ramp (m+2 : ℤ) (-1)) = unitMarks 1 := by
    simp [unitMarks,ramp,liftTape,Span.fixAt,Span.val] <;> ring
  have b : liftTape (Span.fixAt (m+1)) (ramp 1 1) = unitMarks (m+2) := by
    simp [unitMarks,ramp,liftTape,Span.fixAt,Span.val] <;> ring
  have c : liftTape (Span.fixAt (m+1)) (ramp n n) = unitMarks ((m+2)*n) := by
    have pos : 0 < (m+2)*n := by positivity
    simp [unitMarks,pos.ne',ramp,liftTape,Span.fixAt,Span.val] <;> ring
  have endFile := h.tapes.map _ same
  rw [a,b,c] at endFile
  exact endFile

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
