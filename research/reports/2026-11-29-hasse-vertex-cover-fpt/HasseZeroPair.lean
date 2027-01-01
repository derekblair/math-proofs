import HasseDivisionLanes
import HasseStripTest

/-! A local criterion for the two-input bit test. No assumption about
the contents of the destination stacks, parked stacks or either source
suffix is needed. In particular acceptance need not be supplied as a
separate hypothesis once the post-probe file and branch are known. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.ZeroPair
open HasseVertexCoverFPT Replay.Batch WidthPackets DivisionGaps
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def Zeros (n : ℕ) (t : Tape) : Prop :=
  ∃ (a : Span) (tail : Tape), t = (false,a) :: tail ∧ n < a.size 0

private theorem zeros_pull {n : ℕ} {t : Tape} (ok : Zeros n t) :
    ∃ rest, pull 0 ⟨n,0⟩ t = some (some false,rest) := by
  obtain ⟨a,tail,rfl,more⟩ := ok
  let r := a.sub ⟨n,0⟩
  have diff : 0 < r.val 0 := by
    have step : (Span.mk n 0).val 0 = (n : ℤ) := by simp [Span.val]
    unfold r
    rw [Span.sub_val,step]
    unfold Span.size at more
    omega
  have base : 0 < r.base := by simpa [Span.val] using diff
  have live : r.empty 0 ≠ true := by
    intro bad
    unfold Span.empty at bad
    exact (ne_of_gt base) (of_decide_eq_true bad).1
  have pos : r.positive 0 = true := by
    unfold Span.positive
    exact decide_eq_true ⟨base,diff⟩
  refine ⟨(false,r) :: tail,?_⟩
  rw [pull]
  dsimp only
  rw [ite_eq_right live,ite_eq_left pos]

variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
    {l : L} {v : File K} {n : ℕ} {X Y U V : K} {f g : Option Bool → Code K L}

theorem many_zeros (code : P l = .take X f) (second : f (some false) = .take Y g)
    (backTo : g (some false) = .put U false (.put V false (.jump l)))
    (same : eq.same l l = true) (ne : [X,Y,U,V].Nodup) (hn : 0 < n)
    (hx : Zeros n (read X v)) (hy : Zeros n (read Y v)) :
    ∃ w, many P eq 0 l v ⟨n,0⟩ = some (some l,w,⟨n,0⟩,793) := by
  obtain ⟨x,hx⟩ := zeros_pull hx
  obtain ⟨y,hy⟩ := zeros_pull hy
  let a : Span := ⟨n,0⟩
  let src := writeTape Y y (writeTape X x v)
  let out := writeTape U (push 0 a false (read U src)) src
  let dst := writeTape V (push 0 a false (read V out)) out
  have path : issue 0 a (P l) v = some (some l,dst,[(X,1),(Y,1),(U,3),(V,3)]) := by
    nodup_ne ne
    rw [code,issue,hx]
    change prepend a X 1 (issue 0 a (f (some false)) (writeTape X x v)) = _
    rw [second,issue,strip_read_other (by assumption : Y ≠ X),hy]
    change prepend a X 1 (prepend a Y 1 (issue 0 a (g (some false)) src)) = _
    rw [backTo,issue,issue,issue]
    simp [prepend,dst,out,*]
  have pos : a.positive 0 = true := by simp [a,Span.positive,Span.val,hn]
  have full := (compiledIssue_eq P l 0 a v (Span.pos pos le_rfl)).trans path
  have ret : Replay.Batch.back eq l (some l) = true := same
  refine ⟨dst,?_⟩
  rw [many,ite_eq_left pos,full]
  exact ite_eq_left ret

variable {I : Input} {keep : ℕ → Bool} {p : Recorder I keep} {k : ℕ}

structure Ready (p : Recorder I keep) (k : ℕ) : Prop where
  clock : p.state.acc.steps = left k
  quiet : keep 793 = false
  branch : ∃ l X Y U V f g,
    p.state.pc = some l ∧ pairedMatch.same l l = true ∧
    pairedCode l = .take X f ∧ f (some false) = .take Y g ∧
    g (some false) = .put U false (.put V false (.jump l)) ∧ [X,Y,U,V].Nodup ∧
    Zeros (right k-left k) (read X p.state.stacks) ∧
    Zeros (right k-left k) (read Y p.state.stacks)

theorem accepted (h : k < 49) (ready : Ready p k) : DivisionGaps.accepts p k = true := by
  obtain ⟨l,X,Y,U,V,f,g,pc,same,code,second,backTo,ne,hx,hy⟩ := ready.branch
  have pos := Nat.sub_pos_of_lt (address k h).2.2.2.2.1
  obtain ⟨v,hit⟩ := many_zeros code second backTo same ne pos hx hy
  obtain ⟨a,ok,parts⟩ := Passage.constant_of_many pc hit ready.quiet
  exact accepts_of_constant ready.clock ok parts

theorem columns (h : k < 49) (ready : Ready p k) (a b : ℕ) :
    Tandem.checkRanges I a b (fun _ => 793) (Tandem.adjacent (cut k) 32) = true :=
  checked p k h (accepted h ready) a b

end HasseCounting.Stack.SampleSweep.Segment.Witness.ZeroPair
