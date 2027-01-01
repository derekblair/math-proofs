import HasseGuideProduct
import HasseWidthSubmission

/-! On an empty input the copy consists of the two failed pops.
The same push instruction then prepares the positive second factor. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {X S Y Z T : K} {l j k r o : L} {v : File K} {m n : ℕ}

def initial (n : ℕ) : Row :=
  if n = 0 then [strip 1 5,strip 1 5] else copy n

theorem CopySite.initial_pass (s : CopySite P eq X Y T l j k) (ne : [X,Y,T].Nodup)
    (hx : read X v = unitMarks n) (hy : read Y v = []) (ht : read T v = [])
    (stable : Stable v) :
    ∃ w, FlatPass P eq l k v w (initial n) ∧ Stable w ∧
      ∀ i, read i w = if i = Y then unitMarks n else read i v := by
  unfold initial
  split
  · rename_i zero
    subst n
    nodup_ne ne
    obtain ⟨f,code,_,done⟩ := s.fork
    obtain ⟨g,back,_,exit⟩ := s.move
    have a := read_miss (eq := eq) (m := 0) code done (show read X v = [] from hx)
    have b := read_miss (eq := eq) (m := 0) back exit
      ((strip_read_other (show T ≠ X by assumption) [] v).trans ht)
    refine ⟨_,?_,(stable.empty X).empty T,?_⟩
    · rw [FlatPass,List.foldl_cons,receive,a,List.foldl_cons,receive,b,List.foldl_nil]
    intro i
    by_cases x : i = X
    · subst i
      simp [strip_read_other,read_set, *,unitMarks]
    by_cases t : i = T
    · subst i
      simp [read_set, *]
    by_cases y : i = Y
    · subst i
      simp [strip_read_other, *,unitMarks]
    · simp only [strip_read_other x,strip_read_other t,ite_eq_right y]
  · rename_i pos
    exact s.flat (y := 0) ne (Nat.pos_of_ne_zero pos) hx hy ht stable

theorem setup_pass (s : CopySite P eq X Y T l j k) (ne : [X,Y,T].Nodup)
    (step : P k = .put Y true (.jump r))
    (hx : read X v = unitMarks n) (hy : read Y v = []) (ht : read T v = [])
    (stable : Stable v) :
    ∃ w, Accepts P eq l r v w [flat (setup n)] ∧ Stable w ∧
      ∀ i, read i w = if i = Y then unitMarks (n+1) else read i v := by
  obtain ⟨u,pass,st,reads⟩ := s.initial_pass ne hx hy ht stable
  have h : read Y u = unitMarks n := by rw [reads,ite_eq_left rfl]
  have add : push 0 Span.one true (read Y u) = unitMarks (n+1) := by
    rw [h,Nat.add_comm n 1]
    exact push_marks 0 (Nat.zero_lt_succ 0) n
  have tail : FlatPass P eq k r u (writeTape Y (unitMarks (n+1)) u) [strip 1 9] := by
    rw [FlatPass,List.foldl_cons,receive,read_put step,add,List.foldl_nil]
  have words : setup n = initial n ++ [strip 1 9] := by
    unfold setup initial
    by_cases e : n = 0 <;> simp [e]
  rw [words]
  refine ⟨_,(pass.append tail).packet,st.marks _ _,?_⟩
  intro i
  by_cases h : i = Y
  · subst i
    rw [read_set,ite_eq_left rfl]
  · rw [strip_read_other h,reads,ite_eq_right h,ite_eq_right h]

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
