import HasseWeightClock

/-! Outside the coefficient subflow, the clock uses just the input,
the greedy cover, the trials and the changing census. The coefficient
charges enter additively at the valid indices. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
local notation:max s "[" k " ↦ " v "]" => Function.update s k v

def frameTicks (n : ℕ) := 9*n*n + 9*n + 27

def outsideTicks (I : Input) :=
  frameTicks I.n + Loop.ordersTicks I (fun _ => weightTicks I.n (Exec.core I).length)

theorem prepare_exact (I : Input) :
    Runs pairedConsumer.pre (start I) (pairedConsumer.ready I)
      (Points.interpWidthCost I.n + (3*Points.interpWidth I.n + 2)) := by
  have width := Points.interpWidthFlow_exact mount I.n (s := start I) rfl rfl rfl rfl rfl
  let w := Points.interpWidth I.n
  let s : Store Bus := (start I)[Port.work Private.wd ↦ unary w]
  have zero := Arith.zeroWord_runs (W := Port.work Private.wd) (W' := .work .spare)
    (A := .work .acc) (by decide) w (s := s) rfl rfl
  rw [show s (.work .acc) = [] from rfl, List.append_nil, ← Arith.enc_zero] at zero
  exact width.seq zero

/-- The consumer contract supplies the returned words. A separate run
of each suffix gives its duration, independent of those words. -/
theorem priced_orders {I : Input} {p : Flow Bus} {price : ℕ → ℕ}
    (calls : CallPrices I p price) {b : ℕ}
    (round : ∀ j < Loop.rounds I, Loop.valid I j = true → ∀ x : ℕ,
      RunsLE (roundWith p)
        ((Ctrl.roundStore loop I (pairedConsumer.ready I) j)
          [loop .census ↦ ulist (Loop.roundCensus I j)][.work .acc ↦ enc (Points.interpWidth I.n) x])
        ((Ctrl.roundStore loop I (pairedConsumer.ready I) j)
          [loop .census ↦ ulist (Loop.roundCensus I j)]
          [.work .acc ↦ enc (Points.interpWidth I.n) (x + Ctrl.fixedNat (Points.order I j))]) b) :
    Runs (Loop.ordersFlow loop (roundWith p)) (pairedConsumer.ready I)
      ((pairedConsumer.ready I)[.work .acc ↦ enc (Points.interpWidth I.n) (count I)])
      (Loop.ordersTicks I (fun _ => weightTicks I.n (Exec.core I).length) +
        ((Loop.indices I).map price).sum) := by
  rw [← Loop.ordersTicks_add]
  refine Loop.orders_exact loop_inj (pairedConsumer.ready_encoded I)
    (controller_disjoint (.work .acc) (by simp)) (Points.interpWidth I.n)
    (pairedConsumer.ready_zero I) _ ?_
  intro j hj hv x
  let d : Cut := ⟨0,j,x⟩
  have run := round j hj hv x
  have entry := before_eq (I := I) d hj
  dsimp only [d] at entry
  rw [entry] at run ⊢
  exact weighted_exact calls d ⟨hj,hv⟩ run

private theorem frame_eq (I : Input) (a b : ℕ) :
    let w := Points.interpWidth I.n
    Points.interpWidthCost I.n + (3*w+2) +
      (a+b + (w+1 + ((comparisonBits I).length+1 + ((unary I.n).length+1 + (w+1))))) +
        (I.n+1) + (w+1) = frameTicks I.n + a + b := by
  have matrix : (comparisonBits I).length = I.n * I.n := by simp [comparisonBits,Exec.matrix_flat]
  simp only [matrix,length_unary,frameTicks,Points.interpWidth,Points.interpWidthCost,Layout.mulUCost]
  ring

/-- Reattach the actual header, drains, reversal and output protocol. -/
theorem controller_exact {I : Input} {p : Flow Bus} {price : ℕ → ℕ} {bound : ℕ}
    (orders : Runs (Loop.ordersFlow loop (roundWith p)) (pairedConsumer.ready I)
      ((pairedConsumer.ready I)[.work .acc ↦ enc (Points.interpWidth I.n) (count I)])
      (Loop.ordersTicks I (fun _ => weightTicks I.n (Exec.core I).length) +
        ((Loop.indices I).map price).sum))
    (whole : RunsLE (controllerWith p) (start I)
      (slots List.nil List.nil (enc (Points.interpWidth I.n) (count I)).reverse List.nil) bound) :
    Trace (framed (controllerEntry p) (controllerWith p).body)
      (some .header) (slots (encodeInput I) List.nil List.nil List.nil) none (slots List.nil List.nil List.nil (encodeCount (count I)))
      (outsideTicks I + ((Loop.indices I).map price).sum) := by
  let w := Points.interpWidth I.n
  let s := (pairedConsumer.ready I)[Port.work Private.acc ↦ enc w (count I)]
  have wd := Layout.dropU_exact (A := Port.work Private.wd) (s := s) (a := w) rfl
  let s1 := s[Port.work Private.wd ↦ []]
  have table := dropAll_eq (A := loop .table) (comparisonBits I) (s := s1) rfl
  let s2 := s1[loop .table ↦ []]
  have size := dropAll_eq (A := loop .width) (unary I.n) (s := s2) rfl
  have copy := moveAll_eq (A := Port.work Private.acc) (B := .value) (by decide)
    (enc w (count I)) (s := s2[loop .width ↦ []]) rfl
  obtain ⟨_, _, reference⟩ := whole
  have body := (prepare_exact I).seq (orders.seq (wd.seq (table.seq (size.seq copy))))
  have run := body.congr (body.same_end reference) rfl
  have tr := (controllerWith p).wrap_word (controllerEntry p) (controllerEntry_eq p) I run
    (Routines.value_enc_nat _ _ (Points.interpWidth_count I))
  simp only [enc_length] at tr
  rw [outsideTicks, ← frame_eq I]
  exact tr

end HasseCounting.Stack.SampleSweep.Segment
