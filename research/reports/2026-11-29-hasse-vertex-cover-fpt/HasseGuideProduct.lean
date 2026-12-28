import HasseGuideRestore

/-! One unchanged three-packet product at any height at least
three and any positive row width, including a row width of one. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {X S Y Z T : K} {l j k r o : L} {v : File K} {m n : ℕ}

private theorem last_row (site : ProductSite P eq X S Y Z T l j k r o)
    (ne : [X,S,Y,Z,T].Nodup) (hn : 0 < n) (stable : Stable v)
    (d : Deck X S Y Z T n (unitMarks 1) (unitMarks (m+2)) (unitMarks ((m+2)*n)) v) :
    ∃ w, Accepts P eq l o v w [flat ((strip 1 39 :: copy n) ++
        [strip 1 5,strip (m+3) 39,strip 1 5])] ∧ Stable w ∧
      read X w = unitMarks (m+3) ∧ read S w = [] ∧ read Y w = unitMarks n ∧
      read Z w = unitMarks ((m+3)*n) ∧ read T w = [] ∧
      ∀ i, i ∉ [X,S,Y,Z,T] → read i w = read i v := by
  let a := turned X S Y Z T n (unitMarks 0) (unitMarks (m+3)) (unitMarks ((m+3)*n)) v
  have row := (site.fixed (x := 0) ne hn d.source d.scratch d.counter d.saved d.dest).2
  rw [show 1+(m+2) = m+3 by omega,show n+(m+2)*n = (m+3)*n by ring] at row
  have h : Deck X S Y Z T n (unitMarks 0) (unitMarks (m+3)) (unitMarks ((m+3)*n)) a :=
    deck_turn ne _ _ _ _ _
  have st : Stable a := stable.turn _ _ _ _ _ _ _ _ _
  nodup_ne ne
  obtain ⟨w,back,sw,out⟩ := site.restore (by assumption) (Nat.succ_pos (m+2)) h.counter h.saved st
  refine ⟨w,(row.append back).packet,sw,?_,?_,?_,?_,?_,?_⟩
  · rw [out,ite_eq_right (show X ≠ S by assumption),ite_eq_left rfl]
  · rw [out,ite_eq_left rfl]
  · simp [out,h.source,*]
  · simp [out,h.dest,*]
  · simp [out,h.scratch,*]
  · intro i hi
    have is' : i ≠ S := by rintro rfl; exact hi (by simp)
    have ix : i ≠ X := by rintro rfl; exact hi (by simp)
    rw [out,ite_eq_right is',ite_eq_right ix]
    exact turn_other _ _ _ _ _ hi

theorem ProductSite.product_pass (site : ProductSite P eq X S Y Z T l j k r o)
    (ne : [X,S,Y,Z,T].Nodup) (hm : 3 ≤ m) (hn : 0 < n)
    (hx : read X v = unitMarks m) (hs : read S v = []) (hy : read Y v = unitMarks n)
    (hz : read Z v = []) (ht : read T v = []) (stable : Stable v) :
    ∃ w, Accepts P eq l o v w (product m n) ∧ Stable w ∧
      ∀ i, read i w = if i = Z then unitMarks (m*n) else read i v := by
  obtain ⟨q,eqm⟩ : ∃ q, m = q+3 := ⟨m-3,by omega⟩
  subst m
  let a := turned X S Y Z T n (unitMarks (q+2)) (unitMarks 1) (unitMarks n) v
  have first := (site.fixed (x := q+2) (s := 0) (z := 0) ne hn hy ht hx hs hz).2
  have st : Stable a := stable.turn _ _ _ _ _ _ _ _ _
  have d : OpenDeck X S Y Z T q n a := deck_turn ne _ _ _ _ _
  obtain ⟨b,mid,sb,e,elsewhere⟩ := site.cycle ne hn st d
  obtain ⟨w,last,sw,x,s,y,z,t,other⟩ := last_row site ne hn sb e
  have all := (first.packet.append (accepts_tile mid)).append last
  refine ⟨w,all,sw,?_⟩
  intro i
  by_cases mem : i ∈ [X,S,Y,Z,T]
  · nodup_ne ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> simp [*]
  · have diff : i ≠ Z := by rintro rfl; exact mem (by simp)
    rw [other i mem,elsewhere i mem,ite_eq_right diff]
    exact turn_other _ _ _ _ _ mem

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
