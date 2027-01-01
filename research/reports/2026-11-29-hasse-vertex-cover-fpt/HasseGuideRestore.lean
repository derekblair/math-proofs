import HasseGuideCycle

/-! The last row consumes the last counter mark. One failed
counter test, a complete transfer back and one final failed read
belong to the same flat packet. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {X S Y Z T : K} {l j k r o : L} {v : File K} {m n : ℕ}

def Accepts (P : Program K L) (eq : MatchPC L) (l j : L)
    (v w : File K) (xs : List Packet) : Prop :=
  ∀ a : Tally, ∃ b : Tally,
    xs.foldl (acceptPacket P eq) (some ⟨some l,v,a⟩) = some ⟨some j,w,b⟩

theorem Accepts.append {u w : File K} {xs ys : List Packet}
    (p : Accepts P eq l j v u xs) (q : Accepts P eq j k u w ys) :
    Accepts P eq l k v w (xs ++ ys) := by
  intro a
  obtain ⟨b,first⟩ := p a
  obtain ⟨c,last⟩ := q b
  exact ⟨c,by rw [List.foldl_append,first,last]⟩

theorem accepts_tile {g : Guide} {t : Tile} {w : File K}
    (ok : readTile P eq l v t g = some (some j,w)) :
    Accepts P eq l j v w [(g,t)] := by
  intro a
  refine ⟨a.visit t,?_⟩
  rewrite [List.foldl_cons,List.foldl_nil,acceptPacket,ok]; rfl

theorem FlatPass.packet {w : File K} {bs : Row} (p : FlatPass P eq l j v w bs) :
    Accepts P eq l j v w [flat bs] := by
  apply accepts_tile
  rw [readTile,ite_eq_left rfl]
  exact p

theorem ProductSite.restore (site : ProductSite P eq X S Y Z T l j k r o)
    (ne : X ≠ S) (hm : 0 < m) (hx : read X v = []) (hs : read S v = unitMarks m)
    (stable : Stable v) :
    ∃ w, FlatPass P eq l o v w [strip 1 5,strip m 39,strip 1 5] ∧ Stable w ∧
      ∀ i, read i w = if i = S then [] else if i = X then unitMarks m else read i v := by
  obtain ⟨f,code,_,stop⟩ := site.test
  obtain ⟨g,exitCode,move,done⟩ := site.exit
  have a := read_miss (eq := eq) (m := 0) code stop hx
  let u := writeTape X [] v
  have b := read_move (m := 0) exitCode move site.exitSame ne.symm hm
    ((strip_read_other ne.symm [] v).trans hs) (read_set X [] v)
  let t := writeTape X (unitMarks m) (writeTape S [] u)
  have c := read_miss (eq := eq) (m := 0) exitCode done
    (show read S t = [] by unfold t; rw [strip_read_other ne.symm,read_set])
  refine ⟨writeTape S [] t,?_,(((stable.empty X).empty S).marks X m).empty S,?_⟩
  · rw [FlatPass,List.foldl_cons,receive,a,List.foldl_cons,receive,b,
      List.foldl_cons,receive,c,List.foldl_nil]
  · intro i
    by_cases s : i = S
    · subst i
      rw [read_set,ite_eq_left rfl]
    rw [strip_read_other s,ite_eq_right s]
    by_cases x : i = X
    · subst i
      exact (read_set X _ _).trans (ite_eq_left rfl).symm
    · simp only [t,u,strip_read_other x,strip_read_other s,ite_eq_right x]

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
