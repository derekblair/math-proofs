import HasseAffineStep
import HasseAffineSeek

/-! Issue a contiguous window literally. A callback can inspect the
packed configurations without keeping a list or decoding a wide word. -/
namespace HasseCounting.Stack.Replay.Batch

variable {K L A : Type} [DecidableEq K] {P : Program K L}
  {es : List (Edge K L)} {t : Store K} {s : State K L Tally}

def direct (P : Program K L) (see : A → Shot K L → A) :
    ℕ → State K L Tally → A → State K L Tally × A
  | 0, s, b => (s,b)
  | _+1, ⟨none,v,a⟩, b => (⟨none,v,a⟩,b)
  | n+1, ⟨some l,v,a⟩, b =>
    let x := expose P l v
    direct P see n (x.commit a) (see b x)

def focusRange (P : Program K L) (eq : MatchPC L) (depth start len : ℕ)
    (see : A → Shot K L → A) (s : State K L Tally) (b : A) :=
  direct P see len (travel P eq depth start s) b

theorem OnLog.direct (h : OnLog P es t s) (see : A → Shot K L → A)
    (f : A → Edge K L → A)
    (agree : ∀ b l v, see b (Batch.expose P l v) = f b (Batch.expose P l v).edge)
    (len : ℕ) (b : A) :
    let r := Batch.direct P see len s b
    OnLog P es t r.1 ∧ r.1.acc.steps = min (s.acc.steps+len) es.length ∧
      r.2 = ((es.drop s.acc.steps).take len).foldl f b := by
  induction len generalizing s b with
  | zero => exact ⟨h,(min_eq_left h.le).symm,by simp [Batch.direct]⟩
  | succ n ih =>
    obtain ⟨pc,v,a⟩ := s
    cases pc with
    | none =>
      have last : a.steps = es.length := h.halt_iff.mp rfl
      refine ⟨h,show a.steps = min (a.steps+(n+1)) es.length by omega,?_⟩
      change b = ((es.drop a.steps).take (n+1)).foldl f b
      rw [last,List.drop_eq_nil_of_le le_rfl]; rfl
    | some l =>
      let x := Batch.expose P l v
      obtain ⟨next,cut⟩ := h.expose
      obtain ⟨ok,time,out⟩ := ih (s := x.commit a) (b := see b x) next
      refine ⟨ok,?_,?_⟩
      · change (Batch.direct P see n (x.commit a) (see b x)).1.acc.steps =
          min (a.steps+(n+1)) es.length
        rw [time,Shot.time,show a.steps+1+n = a.steps+(n+1) by omega]
      · change (Batch.direct P see n (x.commit a) (see b x)).2 =
          ((es.drop a.steps).take (n+1)).foldl f b
        have update : see b x = f b x.edge := agree b l v
        rw [out,cut,List.take_succ_cons,List.foldl_cons,update]

theorem OnLog.focusRange (h : OnLog P es t s) (eq : MatchPC L) (depth start len : ℕ)
    (see : A → Shot K L → A) (f : A → Edge K L → A)
    (agree : ∀ b l v, see b (Batch.expose P l v) = f b (Batch.expose P l v).edge) (b : A) :
    let r := Batch.focusRange P eq depth start len see s b
    OnLog P es t r.1 ∧ r.1.acc.steps = min (s.acc.steps+start+len) es.length ∧
      r.2 = ((es.drop (s.acc.steps+start)).take len).foldl f b := by
  obtain ⟨arrived,used⟩ := h.travel eq depth start
  obtain ⟨ok,time,out⟩ := arrived.direct see f agree len b
  rw [h.after_travel eq depth start] at out
  rw [used] at time
  exact ⟨ok,time.trans (by omega),out⟩

end HasseCounting.Stack.Replay.Batch
