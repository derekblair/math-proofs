import HasseOrderHistory

/-! Price the order sweep by tuple index. The price supplied by the
consumer may vary across accepted orders. Neither the accumulator nor
any store is an argument of the resulting clock. -/
namespace HasseCounting.Stack.Loop
open HasseVertexCoverFPT Odometer
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
local notation:max s "[" k " ↦ " v "]" => Function.update s k v

def trialTicks (I : Input) (j a : ℕ) :=
  orderedTicks (lessAt (Exec.core I)) (coreTicks I.n (ids (Exec.core I))) (tuple I j)
    (bodyTicks I j a)

def passTicks (I : Input) (j a : ℕ) :=
  trialTicks I j a + decrementTicks (Exec.core I).length (tuple I j)

def loopTicks (I : Input) (price : ℕ → ℕ) :=
  (∑ j ∈ Finset.range (rounds I), (passTicks I j (price j) + 1)) + 1

def ordersTicks (I : Input) (price : ℕ → ℕ) :=
  frontTicks I + (loopTicks I price + closeTicks I)

variable {K : Type} [DecidableEq K] {r : Reg → K}

theorem trial_exact (hr : Function.Injective r) {I : Input} {j a : ℕ} {s t : Store K}
    (hs : Ready r I (tuple I j) s) (ht : t (r .Bad) = []) {p : Flow K}
    (yes : valid I j = true → Runs (body r p) s t (bodyTicks I j a))
    (no : valid I j ≠ true → t = s) :
    Runs (trial r p) s t (trialTicks I j a) := by
  have regs : [r .word,r .P,r .P',r .X,r .Y,r .T,r .X',r .Y',r .R,r .Bad].Nodup :=
    List.Nodup.map hr (by decide : [Reg.word,.P,.P',.X,.Y,.T,.X',.Y',.R,.Bad].Nodup)
  have oracle : [r .core,r .X,r .Y,r .C',r .I',r .T',r .Rf,r .width,r .Ra,r .Rs,r .table,
      r .R].Nodup :=
    List.Nodup.map hr (by decide : [Reg.core,.X,.Y,.C',.I',.T',.Rf,.width,.Ra,.Rs,.table,
      .R].Nodup)
  have disjoint : ∀ A ∈ [r .word,r .P,r .P',r .X,r .Y,r .T,r .X',r .Y',r .R,r .Bad],
      A ∉ [r .core,r .C',r .I',r .T',r .Rf,r .width,r .Ra,r .Rs,r .table] :=
    map_disjoint hr (l := [.word,.P,.P',.X,.Y,.T,.X',.Y',.R,.Bad])
      (m := [.core,.C',.I',.T',.Rf,.width,.Ra,.Rs,.table]) (by decide)
  exact ordered_exact (p := body r p) (cp := bodyTicks I j a) regs
    (coreOracle_exact oracle (Exec.core I)) (oracleOk_steady disjoint)
    (tuple I j) (tuple_lt I j) hs.word (hs.empty _ (by decide)) (hs.empty _ (by decide))
    (hs.empty _ (by decide)) (hs.empty _ (by decide)) (hs.empty _ (by decide))
    (hs.empty _ (by decide)) (hs.empty _ (by decide)) (hs.empty _ (by decide)) hs.oracle
    (fun h => yes ((valid_iff I j).mpr h)) (fun h => no (mt (valid_iff I j).mp h)) ht

theorem loop_exact (hr : Function.Injective r) {I : Input} {s : Store K}
    (hs : Ready r I (tuple I 0) s) {p : Flow K} {Acc : K} (hA : ∀ x, r x ≠ Acc)
    (f : ℕ → List Bool → List Bool) (price : ℕ → ℕ)
    (hk : ∀ j < rounds I, valid I j = true →
      Runs p ((stage r I s Acc f j)[r .census ↦ ulist (roundCensus I j)])
        (((stage r I s Acc f j)[r .census ↦ ulist (roundCensus I j)])
          [Acc ↦ f j (acc I f (s Acc) j)]) (price j)) :
    Runs (loopFlow r p) s (s[Acc ↦ acc I f (s Acc) (rounds I)]) (loopTicks I price) := by
  obtain ⟨hG, hG', hGA, hstep, h0, hN⟩ := stage_invariants hr hs hA f
  obtain ⟨P, init, go, decStep, stop⟩ := stage_control_exact hr hG hG'
  let decFlow := decrement (r .word) (r .E) (r .bound) (r .T) (r .F)
  have pass (j : ℕ) (hj : j < rounds I) :
      Runs (.seq (trial r p) decFlow) (stage r I s Acc f j) (P (j+1))
        (passTicks I j (price j)) := by
    refine Runs.seq (a := trialTicks I j (price j)) ?_ (decStep j hj)
    apply trial_exact (a := price j) hr (hG' j hj)
    · rw [Function.update_of_ne (hr.ne (by decide : Reg.Bad ≠ Reg.word))]
      exact (hG (j+1)).empty _ (by decide)
    · intro hv
      rw [hstep, acc, ite_eq_left hv]
      exact (body_metered hr hv (hG' j hj) hA (Metered.fixed (hk j hj hv))).run
    · intro hv
      rw [hstep, acc, ite_eq_right hv, ← hGA j]
      exact Function.update_eq_self Acc _
  have run := Runs.loop_of (rounds I) P (stage r I s Acc f) (fun j => passTicks I j (price j))
    go pass stop
  rw [init,h0,hN] at run
  exact run

/-- Lift the variable prices through the actual partial sums. -/
theorem orders_exact (hr : Function.Injective r) {I : Input} {s : Store K}
    (hs : Encoded r I s) {p : Flow K} {Acc : K} (hA : ∀ x, r x ≠ Acc)
    (W : ℕ) (h0 : s Acc = enc W 0) (price : ℕ → ℕ)
    (hk : ∀ j < rounds I, valid I j = true → ∀ x : ℕ,
      Runs p ((Ctrl.roundStore r I s j)[r .census ↦ ulist (roundCensus I j)][Acc ↦ enc W x])
        ((Ctrl.roundStore r I s j)[r .census ↦ ulist (roundCensus I j)]
          [Acc ↦ enc W (x + Ctrl.fixedNat (pick (Exec.core I) (tuple I j)))]) (price j)) :
    Runs (ordersFlow r p) s (s[Acc ↦ enc W (count I)]) (ordersTicks I price) := by
  let g (j : ℕ) := Ctrl.fixedNat (pick (Exec.core I) (tuple I j))
  have inside : Runs (loopFlow r p) (start r I s)
      ((start r I s)[Acc ↦ acc I (Ctrl.addTerm W g) (start r I s Acc) (rounds I)])
      (loopTicks I price) := loop_exact hr (hs.ready hr) hA (Ctrl.addTerm W g) price ?_
  · rw [Ctrl.start_other r I s Acc hA, h0, Ctrl.acc_enc] at inside
    unfold g at inside
    rw [Ctrl.terms_eq I] at inside
    exact orders_close hr hs hA inside
  intro j hj hv
  rw [Ctrl.stage_store r I s Acc hA (Ctrl.addTerm W g) j (ulist (roundCensus I j)),
    Ctrl.start_other r I s Acc hA, h0, Ctrl.acc_enc, Ctrl.addTerm_enc]
  simp only [Function.update_idem]
  exact hk j hj hv _

private theorem pass_add (I : Input) (j a b : ℕ) :
    passTicks I j (a+b) = passTicks I j a + (if valid I j then b else 0) := by
  unfold passTicks trialTicks orderedTicks bodyTicks
  by_cases h : valid I j = true
  · simp only [h, (valid_iff I j).mp h, ↓reduceIte]
    omega
  · simp only [ite_eq_right h, ite_eq_right (mt (valid_iff I j).mpr h), Nat.add_zero]

/-- A rejected tuple still pays for its scan, violation drain and borrow. -/
theorem ordersTicks_add (I : Input) (price extra : ℕ → ℕ) :
    ordersTicks I (fun j => price j + extra j) =
      ordersTicks I price + ((indices I).map extra).sum := by
  have splitCost (n : ℕ) :
      (∑ j ∈ Finset.range n, (passTicks I j (price j + extra j) + 1)) =
        (∑ j ∈ Finset.range n, (passTicks I j (price j) + 1)) +
          (((List.range n).filter (valid I)).map extra).sum := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,pass_add,List.range_succ,
        List.filter_append,List.map_append,List.sum_append]
      cases h : valid I n <;> simp [h] <;> omega
  unfold ordersTicks loopTicks indices
  rw [splitCost]
  omega

end HasseCounting.Stack.Loop
