import HasseSweepMount

/-! Compare the two unary counts already present in a round. The
comparison restores both counts and the branch consumes its flag.
Neither continuation sees any change to the store. -/
namespace HasseCounting.Stack.SampleSweep
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def ifFull (yes no : Flow Bus) : Flow Bus :=
  .seq (cmpFlow (loop .size) (loop .width) (slot .a) (slot .b) (slot .z) (· == .eq))
    (.test (Odometer.popCode (slot .z)) yes no)

/-- The exact charge before entering a continuation is 3 min(h,n)+4. -/
theorem ifFull_exact {s t : Store Bus} {h n c : ℕ} {yes no : Flow Bus}
    (size : s (loop .size) = unary h) (width : s (loop .width) = unary n)
    (a : s (slot .a) = []) (b : s (slot .b) = [])
    (run : Runs (if h = n then yes else no) s t c) :
    Runs (ifFull yes no) s t (3 * min h n + 3 + (c+1)) := by
  have cmp := cmpFlow_runs (X := loop .size) (Y := loop .width)
    (X' := slot .a) (Y' := slot .b) (R := slot .z) (by constructor <;> decide)
    (· == .eq) (s := s) (x := h) (y := n) size width a b
  rw [Odometer.compare_eq_eq] at cmp
  have pop (v : Bool) : execute (Odometer.popCode (slot .z))
      (Function.update s (slot .z) (v :: s (slot .z))) = (some v,s) := by
    simp [Odometer.popCode, execute]
  unfold ifFull
  refine cmp.seq ?_
  by_cases e : h = n
  · rw [ite_eq_left e] at run
    rw [decide_eq_true e]
    exact Runs.yes (pop true) run
  · rw [ite_eq_right e] at run
    rw [decide_eq_false e]
    exact Runs.no (pop false) run

theorem ifFull_runs {s t : Store Bus} {h n c : ℕ} {yes no : Flow Bus}
    (size : s (loop .size) = unary h) (width : s (loop .width) = unary n)
    (a : s (slot .a) = []) (b : s (slot .b) = [])
    (run : RunsLE (if h = n then yes else no) s t c) :
    RunsLE (ifFull yes no) s t (3 * min h n + 3 + (c+1)) := by
  obtain ⟨d, le, steps⟩ := run
  exact (ifFull_exact (yes := yes) (no := no) size width a b steps).le (by omega)

end HasseCounting.Stack.SampleSweep
