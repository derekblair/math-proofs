import HasseEdgeWriteSplit

/-! Width affects the clock only through arithmetic and word moves.
In particular, coefficient tests, the zero branch of an entry and
all rank computations are independent of the width. Interpolate only
after proving the quadratic identity, with no division in ℕ. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Write
open SystemTables CoMoMRecursiveEvaluator CoMoMSquareSystem
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

def Quad (f : ℕ → ℕ) : Prop :=
  ∀ w, 2*f w + 3*w*f 0 + 2*w^2*f 1 + w*f 2 =
    (w^2+2)*f 0 + 4*w*f 1 + w^2*f 2

private theorem plus {f g : ℕ → ℕ} (hf : Quad f) (hg : Quad g) :
    Quad (fun w => f w + g w) := by
  intro w
  simp only [Nat.mul_add]
  have h := hf w
  have k := hg w
  omega

private theorem constQ (a : ℕ) : Quad (fun _ => a) := by intro w; ring

private theorem sumQ {α : Type} {s : Finset α} {f : α → ℕ → ℕ}
    (h : ∀ i, Quad (f i)) : Quad (fun w => ∑ i ∈ s, f i w) := by
  intro w
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => h i w)

private theorem entryQ (k j : ℕ) : Quad (fun w => Dot.entryTicks w 2 k j) := by
  intro w
  simp only [Dot.entryTicks, Layout.acceptTicks, Layout.emitTicks, Layout.powCost,
    Routines.mulCost, Mul.ticks]
  split_ifs <;> ring

private theorem weightQ (k : Fin 6) (j : ℕ) :
    Quad (fun w => Dot.weightTicks w 2 j units k) := by
  unfold Dot.weightTicks
  refine plus (entryQ _ _) ?_
  intro w
  simp only [Dot.multiplicityTicks, Dot.productCost, Routines.mulCost, Mul.ticks]
  ring

private abbrev X := OffsetBelow (Alphabet 2) (Fintype.card (Fin 6))
private abbrev Y := OffsetLE (Alphabet 2) (Fintype.card (Fin 6))

private theorem tryQ (k : Fin 6) (x : X) (y : Y) (j : Alphabet 2) :
    Quad (fun w => tryTicks w 2 k x y j) := by
  unfold tryTicks
  refine plus (constQ _) (plus ?_ (constQ _))
  by_cases h : shiftedMatch x y j = true
  · simp only [ite_eq_left h, negTicks]
    exact plus (by intro w; ring) (plus (entryQ _ _) (by intro w; ring))
  · simp only [ite_eq_right h]
    exact constQ _

private theorem scanQ (k : Fin 6) (x : X) (y : Y) :
    Quad (fun w => scanShiftTicks w 2 k x y) := by
  unfold scanShiftTicks
  refine plus (by intro w; ring) (plus (plus (sumQ ?_) (constQ _)) (constQ _))
  intro i
  refine plus ?_ (constQ _)
  by_cases hi : i < 2
  · simp only [shiftStepTicks, dite_eq_left hi]
    exact tryQ _ _ _ _
  · simp only [shiftStepTicks, dite_eq_right hi]
    exact constQ _

private theorem ceQ (k : Fin 6) (x : X) (y : Y) (l : Fin 6) :
    Quad (fun w => ceTicks w 2 k x y l) := by
  unfold ceTicks
  refine plus (constQ _) (plus (plus (constQ _) ?_) (constQ _))
  by_cases hk : k.val = l.val
  · simp only [ite_eq_left hk, sameTicks]
    refine plus (constQ _) (plus ?_ (constQ _))
    by_cases eq : digitsOf y.val = digitsOf x.val
    · simp only [ite_eq_left eq]
      intro w; ring
    · simp only [ite_eq_right eq]
      exact scanQ _ _ _
  · simp only [ite_eq_right hk]
    intro w; ring

private theorem pcQ (k : Fin 6) (x : X) (y : Y) (j : Alphabet 2) :
    Quad (fun w => pcTicks w 2 units k x y j) := by
  simp only [pcTicks, pcTestTicks]
  refine plus (constQ _) (plus (plus (constQ _) (plus ?_ (constQ _))) (constQ _))
  by_cases h : shiftedMatch x y j = true
  · simp only [ite_eq_left h, weightWordTicks]
    exact plus (weightQ _ _) (by intro w; ring)
  · simp only [ite_eq_right h]
    intro w; ring

private theorem slotQ (k : Fin 6) (x y : Alphabet 2 → ℕ) {f : ℕ → ℕ} (h : Quad f) :
    Quad (fun w => useSlotTicks w k x y (f w)) := by
  unfold useSlotTicks
  exact plus (constQ _) (plus h (by intro w; ring))

private theorem ordinaryQ (c : Unknown (Alphabet 2) (Fin 6)) (e : Row (Alphabet 2) (Fin 6)) :
    Quad (fun w => ordinaryTicks w 2 units c e) := by
  rcases e with ⟨l,x⟩ | ⟨j,x⟩
  · simp only [ordinaryTicks]
    exact plus (constQ _) (slotQ _ _ _ (ceQ _ _ _ _))
  · simp only [ordinaryTicks]
    exact plus (constQ _) (slotQ _ _ _ (pcQ _ _ _ _))

private theorem dotStepQ (k : Fin 6) : Quad (fun w => Dot.stepTicks w 2 2 units k) := by
  unfold Dot.stepTicks Dot.termTicks
  refine plus (plus (weightQ _ _) ?_) (by intro w; ring)
  intro w
  simp only [Dot.originCost, Records.readCost, Dot.productCost, Routines.mulCost, Mul.ticks]
  ring

private theorem dotQ : Quad (fun w => Dot.ticks w 2 2 units) := by
  unfold Dot.ticks Dot.sumTicks
  refine plus (by intro w; ring)
    (plus (plus (plus (sumQ ?_) (constQ _)) (constQ _)) (by intro w; ring))
  intro j
  refine plus ?_ (constQ _)
  by_cases hj : j < 6
  · simp only [Dot.iterationTicks, dite_eq_left hj]
    exact dotStepQ _
  · simp only [Dot.iterationTicks, dite_eq_right hj]
    exact constQ _

private theorem offsetQ (u : Alphabet 2 → ℕ) :
    Quad (fun w => Dot.atOffsetTicks w 2 units u) := by
  simp only [Dot.atOffsetTicks]
  refine plus (constQ _) (plus ?_ (plus dotQ (by intro w; ring)))
  intro w
  simp only [exposeCost, Layout.mulUCost]
  ring

private theorem scaledQ (e : Row (Alphabet 2) (Fin 6)) :
    Quad (fun w => scaledTicks w 2 0 e) := by
  unfold scaledTicks
  refine plus (by intro w; ring) (plus ?_ (by intro w; ring))
  rcases e with ⟨k,u⟩ | ⟨j,u⟩
  · simp only [scaledBodyTicks, SystemTables.termTicks, activeEntryTicks]
    refine plus (constQ _) (plus (plus ?_ (plus
      (plus (constQ _) (plus (entryQ _ _) (constQ _))) ?_)) (by intro w; ring))
    · intro w
      simp only [extraTicks, Records.readCost]
      ring
    · intro w
      simp only [levelProductTicks, levelWordCost, Dot.productCost, Routines.mulCost, Mul.ticks]
      ring
  · simp only [scaledBodyTicks]
    refine plus (constQ _) ?_
    intro w
    simp only [diffTicks, digitTicks, Dot.multiplicityTicks, targetTicks, Records.readCost,
      Dot.productCost, Routines.mulCost, Mul.ticks]
    ring

private theorem rightQ (q : Address) : Quad (fun w => rhs w q) := by
  simp only [rhs]
  exact plus (plus (constQ _) (offsetQ _)) (scaledQ _)

theorem common_quad : Quad common := by
  change Quad (fun w => common w)
  unfold common
  refine plus (plus (by intro w; ring) (sumQ ?_)) (sumQ rightQ)
  intro p
  exact sumQ (fun q => ordinaryQ (col p) (eqn q))

end HasseCounting.Stack.SampleSweep.Segment.Write
