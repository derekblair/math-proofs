import HasseGuideTurn

/-! The opening row installs all five keys in the file. Later
writes to those keys change only the tapes. No hypothesis on the
order or even presence of scratch entries is needed on entry. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {K : Type} [DecidableEq K] {X S Y Z T : K} {v : File K}
  {n : ℕ} {a b c : Tape}

structure Deck (X S Y Z T : K) (n : ℕ) (a b c : Tape) (v : File K) : Prop where
  installed : ∀ i ∈ [X,S,Y,Z,T], i ∈ namesOf v
  counter : read X v = a
  saved : read S v = b
  source : read Y v = unitMarks n
  dest : read Z v = c
  scratch : read T v = []

theorem deck_turn (ne : [X,S,Y,Z,T].Nodup) (n : ℕ) (a b c : Tape) (v : File K) :
    Deck X S Y Z T n a b c (turned X S Y Z T n a b c v) := by
  nodup_ne ne
  constructor
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> simp [turned,copied,mem_set]
  all_goals simp [turned,copied,strip_read_other,read_set, *]

theorem turn_other (n : ℕ) (a b c : Tape) (v : File K) {i : K}
    (hi : i ∉ [X,S,Y,Z,T]) : read i (turned X S Y Z T n a b c v) = read i v := by
  simp only [List.mem_cons,List.not_mem_nil,not_or] at hi
  obtain ⟨ix,is',iy,iz,it,_⟩ := hi
  simp only [turned,copied,strip_read_other ix,strip_read_other is',strip_read_other iy,
    strip_read_other iz,strip_read_other it]

theorem Deck.order (h : Deck X S Y Z T n a b c v) (u w z : Tape) :
    namesOf (turned X S Y Z T n u w z v) = namesOf v := by
  have x := h.installed X (by simp)
  have s := h.installed S (by simp)
  have y := h.installed Y (by simp)
  have t := h.installed T (by simp)
  have d := h.installed Z (by simp)
  simp only [turned,copied,names_set,ite_eq_left x,ite_eq_left s,ite_eq_left y,
    ite_eq_left t,ite_eq_left d]

theorem Deck.map (h : Deck X S Y Z T n a b c v) (g : Span → Span)
    (fixed : liftTape g (unitMarks n) = unitMarks n) :
    Deck X S Y Z T n (liftTape g a) (liftTape g b) (liftTape g c) (mapFile g v) := by
  constructor
  · rw [names_map]; exact h.installed
  · rw [read_mapFile,h.counter]
  · rw [read_mapFile,h.saved]
  · rw [read_mapFile,h.source,fixed]
  · rw [read_mapFile,h.dest]
  · rewrite [read_mapFile,h.scratch]; rfl

theorem Deck.agree {w : File K} (h : Deck X S Y Z T n a b c v)
    (d : Deck X S Y Z T n a b c w) (outside : ∀ i, i ∉ [X,S,Y,Z,T] → read i v = read i w)
    (i : K) : read i v = read i w := by
  by_cases mem : i ∈ [X,S,Y,Z,T]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact h.counter.trans d.counter.symm
    · exact h.saved.trans d.saved.symm
    · exact h.source.trans d.source.symm
    · exact h.dest.trans d.dest.symm
    · exact h.scratch.trans d.scratch.symm
  · exact outside i mem

theorem Stable.turn (h : Stable v) (X S Y Z T : K) (n x s z : ℕ) :
    Stable (turned X S Y Z T n (unitMarks x) (unitMarks s) (unitMarks z) v) :=
  ((h.marks X x).marks S s).copyOut Y Z T n z

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
