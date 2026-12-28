import HasseGuideCopy

/-! The five bands in one turn of a product. Both computations
end on the same counter label with the same *ordered* list of tapes. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {X S Y Z T : K} {l j k r o : L} {v : File K} {m n : ℕ}

structure ProductSite (P : Program K L) (eq : MatchPC L) (X S Y Z T : K)
    (l j k r o : L) : Prop where
  test : ∃ f : Option Bool → Code K L, P l = .take X f ∧
    f (some true) = .put S true (.jump j) ∧ f none = .jump r
  body : CopySite P eq Y Z T j k l
  exit : ∃ f : Option Bool → Code K L, P r = .take S f ∧
    f (some true) = .put X true (.jump r) ∧ f none = .jump o
  testSame : eq.same l l = true
  exitSame : eq.same r r = true
  enter : j ≠ l
  inner : k ≠ l

def turned (X S Y Z T : K) (n : ℕ) (a b c : Tape) (v : File K) :=
  copied Y Z T n c (writeTape S b (writeTape X a v))

theorem ProductSite.turn (site : ProductSite P eq X S Y Z T l j k r o)
    (ne : [X,S,Y,Z,T].Nodup) (hn : 0 < n) (hy : read Y v = unitMarks n) (ht : read T v = [])
    {a b c : Tape} (pa : pull m Span.one (read X v) = some (some true,a))
    (pb : push m Span.one true (read S v) = b) (pc : push m ⟨n,0⟩ true (read Z v) = c) :
    let w := turned X S Y Z T n a b c v
    let row := strip 1 39 :: copy n
    Replay.Batch.loop P eq m l 5 l v = some (w,row) ∧
      row.foldl (receive P eq m) (some (some l,v)) = some (some l,w) := by
  obtain ⟨f,code,go,_⟩ := site.test
  nodup_ne ne
  let u := writeTape S b (writeTape X a v)
  have start : band P eq m l v = some (some j,u,strip 1 39) := by
    have test := band_counter (eq := eq) code go site.enter (by assumption) pa
    rw [pb] at test
    exact test
  have ys : read Y u = unitMarks n := by simp [u,strip_read_other,*]
  have ts : read T u = [] := by simp [u,strip_read_other,*]
  have zs : push m ⟨n,0⟩ true (read Z u) = c := by
    rw [show read Z u = read Z v by simp [u,strip_read_other,*],pc]
  have distinct : [Y,Z,T].Nodup := by nodup_intro
  constructor
  · obtain ⟨p,q,t,h₁,h₂,h₃,h₄⟩ := site.body.four distinct hn ys ts m
    rw [zs] at h₄
    exact loop_five site.enter site.inner site.testSame start h₁ h₂ h₃ h₄
  · have test : receive P eq m (some (some l,v)) (strip 1 39) = some (some j,u) :=
      read_produced_band start
    have row := site.body.row distinct hn ys ts m
    rw [zs] at row
    rw [List.foldl_cons,test]
    exact row

theorem pull_mark (m n : ℕ) :
    pull m Span.one (unitMarks (n+1)) = some (some true,unitMarks n) := by
  cases n with
  | zero => simp [unitMarks,pull,Span.one,Span.sub,Span.empty,Span.val]
  | succ n =>
    simp [unitMarks,pull,Span.one,Span.sub,Span.empty,Span.positive,Span.val] <;>
      (try split_ifs) <;> omega

theorem ProductSite.fixed (site : ProductSite P eq X S Y Z T l j k r o)
    (ne : [X,S,Y,Z,T].Nodup) (hn : 0 < n) (hy : read Y v = unitMarks n) (ht : read T v = [])
    {x s z : ℕ} (hx : read X v = unitMarks (x+1)) (hs : read S v = unitMarks s)
    (hz : read Z v = unitMarks z) :
    let w := turned X S Y Z T n (unitMarks x) (unitMarks (1+s)) (unitMarks (n+z)) v
    let row := strip 1 39 :: copy n
    Replay.Batch.loop P eq 0 l 5 l v = some (w,row) ∧ FlatPass P eq l l v w row :=
  site.turn (m := 0) ne hn hy ht (by rw [hx,pull_mark])
    (by rw [hs]; exact push_marks 0 (Nat.zero_lt_succ 0) s) (by rw [hz,push_marks 0 hn])

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
