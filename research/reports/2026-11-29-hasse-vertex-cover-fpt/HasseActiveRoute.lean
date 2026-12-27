import HasseActiveFrames

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Grid
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def flipped : Wiring Reg := ⟨c,b,a,d,e,f,g⟩

/-- Test the negative first, so even the least signed word never needs
to be negated. Both continuations of the second test undo the negation. -/
def activeRoute (negative zero positive : Flow Reg) : Flow Reg :=
  let back := fun p => Flow.seq (moveWord a (work 20) aux) p
  let undo := fun p => Flow.seq (negFlow flipped) (back p)
  .seq (popWord pw tmp (work 20) a aux)
    (signFlow alu (back negative)
      (.seq (negFlow alu) (signFlow flipped (undo positive) (undo zero))))

structure RouteReady (s : Store Reg) (w : ℕ) (x : ℤ) (tail : List Bool) : Prop where
  top : s (work 20) = enc (w+1) x ++ tail
  width : s pw = unary (w+1)
  temp : s tmp = []
  scratch : s aux = []
  left : s a = []
  out : s c = []
  saved : s e = []

private theorem signExact (u : Wiring Reg) (hu : u.list.Nodup)
    {s t : Store Reg} {w n : ℕ} {x : ℤ} {p q : Flow Reg}
    (lo : -2^w ≤ x) (hi : x < 2^w) (hl : s u.lhs = enc (w+1) x)
    (hs : s u.saved = []) (run : Runs (if x < 0 then p else q) s t n) :
    Runs (signFlow u p q) s t (2*w+4+n) := by
  exact signFlow_runs u hu w x lo hi hl hs (by simpa using run)

/-- Negative words bypass both negations and the second sign test. -/
def activeTicks (w : ℕ) (x : ℤ) := if x < 0 then 8*w+15 else 14*w+27

theorem activeRoute_exact {s t : Store Reg} {w n : ℕ} {x : ℤ} {tail : List Bool}
    {negative zero positive : Flow Reg} (h : RouteReady s w x tail)
    (lo : -2^w ≤ x) (hi : x < 2^w)
    (run : Runs (if x < 0 then negative else if x = 0 then zero else positive) s t n) :
    Runs (activeRoute negative zero positive) s t (activeTicks w x + n) := by
  let v := s[work 20 ↦ tail][a ↦ enc (w+1) x]
  have pop := popWord_runs (I := pw) (I' := tmp) (B := a) (T := aux)
    (by decide) _ _ h.top (by rw [enc_length,h.width]) h.temp h.scratch
  rw [h.left,List.append_nil,enc_length] at pop
  have back (p : Flow Reg) (hp : Runs p s t n) :
      Runs (.seq (moveWord a (work 20) aux) p) v t (2*w+4+n) := by
    have mv := moveWord_runs (A := a) (B := work 20) (T := aux)
      (by decide) (enc (w+1) x) (s := v) rfl h.scratch
    rw [enc_length] at mv
    refine ((mv.congr (t' := s) ?_ rfl).seq hp).congr rfl (by omega)
    symm
    funext i
    by_cases ha : i = a
    · subst i; exact h.left
    by_cases hw : i = work 20
    · subst i; exact h.top
    simp [v,ha,hw]
  unfold activeRoute
  refine (pop.seq (signExact alu (by decide) lo hi (s := v) rfl h.saved
    (n := (if x < 0 then 2*w+4 else 8*w+16)+n) ?_)).congr rfl
      (by unfold activeTicks; split <;> omega)
  by_cases hx : x < 0
  · simp only [ite_eq_left hx] at run ⊢
    exact back _ run
  simp only [ite_eq_right hx] at run ⊢
  let u := v[a ↦ []][c ↦ enc (w+1) (-x)]
  have neg := negFlow_runs alu (by decide) (w+1) x (s := v) rfl h.out h.saved
  have undo := negFlow_runs flipped (by decide) (w+1) (-x) (s := u) rfl rfl h.saved
  rw [neg_neg] at undo
  have eq : u[c ↦ []][a ↦ enc (w+1) x] = v := by
    funext i
    by_cases ha : i = a
    · subst i; rfl
    by_cases hc : i = c
    · subst i; exact h.out.symm
    simp [u,ha,hc]
  change Runs _ _ (u[c ↦ []][a ↦ enc (w+1) x]) _ at undo
  rw [eq] at undo
  refine (neg.seq (signExact flipped (by decide) (w := w) (x := -x)
    (s := u) (by omega) (by omega) rfl h.saved (n := 4*w+8+n) ?_)).congr rfl (by omega)
  by_cases hz : x = 0
  · rw [ite_eq_left hz] at run
    rw [ite_eq_right (by omega : ¬ -x < 0)]
    exact (undo.seq (back _ run)).congr rfl (by omega)
  rw [ite_eq_right hz] at run
  rw [ite_eq_left (by omega : -x < 0)]
  exact (undo.seq (back _ run)).congr rfl (by omega)

theorem activeRoute_runs {s t : Store Reg} {w n : ℕ} {x : ℤ} {tail : List Bool}
    {negative zero positive : Flow Reg} (h : RouteReady s w x tail)
    (lo : -2^w ≤ x) (hi : x < 2^w)
    (run : RunsLE (if x < 0 then negative else if x = 0 then zero else positive) s t n) :
    RunsLE (activeRoute negative zero positive) s t (14*w+27+n) := by
  obtain ⟨m, le, steps⟩ := run
  exact (activeRoute_exact h lo hi steps).le (by unfold activeTicks; split <;> omega)

end HasseCounting.Stack.SampleSweep
