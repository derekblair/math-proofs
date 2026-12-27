import HasseOrderClock
import HasseSegmentComplete

/-! Count the factorial and accumulation suffix after any interpolation.
Its duration depends on the number of labels and types alone. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT Reg
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
local notation:max s "[" k " ↦ " v "]" => Function.update s k v

def weightTicks (n h : ℕ) :=
  let w := Points.interpWidth n
  3*(n+types h) + 8*(w-1) + 20 +
    (n*(16*w+20+Routines.mulCost w) + types h*(4*w+8)) + (8*w+8)

private theorem factSum (w : ℕ) (l : List ℕ) :
    (l.map fun a => Arith.runFactCost w a + 1).sum =
      l.sum*(16*w+20+Routines.mulCost w) + l.length*(4*w+8) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.sum_cons,List.length_cons,Arith.runFactCost]
    ring

theorem weightTicks_eq (I : Input) (j : ℕ) :
    Arith.factorialsCost (Points.interpWidth I.n-1) (Loop.roundCensus I j) +
        (8*Points.interpWidth I.n+8) = weightTicks I.n (Exec.core I).length := by
  rw [weightTicks,Arith.factorialsCost, Nat.sub_add_cancel (Points.interpWidth_pos I.n), factSum,
    Loop.sum_roundCensus,Loop.length_roundCensus]

/-- Only the width and the destination of the coefficient need be known
to price the suffix. Its value may depend on the entire input. -/
def CallPrices (I : Input) (p : Flow Bus) (price : ℕ → ℕ) : Prop :=
  ∀ d, Valid I d → ∃ v : ℤ, Runs p (before I d)
    ((before I d)[.work .out ↦ enc (Points.interpWidth I.n) v]) (price d.index)

theorem weighted_exact {I : Input} {p : Flow Bus} {price : ℕ → ℕ}
    (calls : CallPrices I p price) (d : Cut) (valid : Valid I d) {t : Store Bus} {b : ℕ}
    (whole : RunsLE (roundWith p) (before I d) t b) :
    Runs (roundWith p) (before I d) t
      (weightTicks I.n (Exec.core I).length + price d.index) := by
  obtain ⟨v, call⟩ := calls d valid
  let w := Points.interpWidth I.n
  let l := Loop.roundCensus I d.index
  let s := (before I d)[Port.work Private.out ↦ enc w v]
  have clear (a : ℤ) : unit.Clear ((before I d)[Port.work Private.out ↦ enc w a]) := by
    intro x hx
    simp only [unit, Arith.Wiring.list, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have weight := Cons.factorials_bits unit (A := loop .census) (X := slot z)
    (W := .work .wd) (W' := slot tmp) (N := slot aux) (N' := slot save)
    (One := slot one) (C := slot point) (P := .work .out) (T := slot base) (T' := slot total)
    (by decide) (Points.interpWidth_pos I.n) l v (s := s)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (clear v) rfl rfl
  have add := Cons.addToFlow_runs unit (X := .work .out) (C := .work .acc) (T := slot tmp)
    (by decide) w (d.acc : ℤ) (v * Arith.factProd l)
    (s := s[Port.work Private.out ↦ enc w (v * Arith.factProd l)]) rfl rfl
    (by simp only [s,Function.update_idem]; exact clear _) rfl
  obtain ⟨_, _, reference⟩ := whole
  have run := (call.seq weight).seq add
  refine run.congr (run.same_end reference) ?_
  rw [← weightTicks_eq I d.index]
  unfold l w
  omega

end HasseCounting.Stack.SampleSweep.Segment
