import HasseDescentClock
import HasseFillClock
import HasseFinishClock

/-! Reconstruct a root time by recursion on alphabet size. Both the
scalar call and every shifted slot call have strictly smaller alphabet.
The only observed flows are the assembler and final dot product inside
pairedFinishTicks. The recursion never times a child by running it. -/
namespace HasseCounting.Stack.SampleSweep.Clock
open Reg Arith CoMoMRecursiveEvaluator CoMoMActualStep CoMoMContraction
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

abbrev Timer (M r : ℕ) :=
  (Fin M → Alphabet r → ℚ) → (Fin M → ℕ) → (Alphabet r → ℤ) → Store Reg → Bool → ℕ

variable {M r w limit : ℕ}

/-- The two pushes issuing this call are counted at the parent.
Include the end marker, the three return tests and the deposit here. -/
def childTicks (w : ℕ) (V : Bool → ℕ) := V false+1+3+(4*w+7)

noncomputable def cellTicks (w : ℕ) (sub : Timer M r) (v : Store Reg)
    (m : Fin M → ℕ) (D : Fin M → Alphabet r → ℚ) (p : Alphabet r → ℤ) (j : ℕ) (k : Fin M) :=
  let q := shiftedP M p j
  let u := cellFrame (blockFrame v m D p w j) m D q w k
  childTicks w (sub D (VertexCoverMoments.bump m k) q u)

noncomputable def finishTicks (w limit : ℕ) (D : Fin M → Alphabet (r+1) → ℚ)
    (m : Fin M → ℕ) (p : Alphabet (r+1) → ℤ) (s : Store Reg) :=
  pairedFinishTicks limit w ((p (active (Alphabet r))).toNat - 1)
    (scalarStore s m D p w) (levelCell D m (subTarget p))

noncomputable def positiveTicks (w limit : ℕ) (sub : Timer M r)
    (D : Fin M → Alphabet (r+1) → ℚ) (m : Fin M → ℕ) (p : Alphabet (r+1) → ℤ) (s : Store Reg) :=
  let q := subTarget p
  let v := scalarStore s m D p w
  let scalar := sub (inactiveD D) m q (marked (tagged (down s w p) false))
  let cells := cellTicks w sub v m (inactiveD D) q
  childTicks w scalar + (fillTicks M r (blockTicks w r m cells) + finishTicks w limit D m p s)

/-- On zero, stay in the existing search or return loop. On a
positive coordinate, start a tagged scalar call and fill the bank.
A negative coordinate terminates the descent immediately. -/
noncomputable def visit (M w limit : ℕ) : (r : ℕ) → Timer M r
  | 0 => fun _ _ _ _ root => guards root + 1 + (3*w+7)
  | r+1 => fun D m p s root =>
    let x := p (active (Alphabet r))
    let sub := visit M w limit r
    coordinate root w x +
      (if x < 0 then 3*(w+1)+2
       else if x = 0 then sub (inactiveD D) m (subTarget p) (down s w p) root
       else 2 + positiveTicks w limit sub D m p s + (if root then 1 else 0))

abbrev bankCode := bankHandlers SystemTables.pairedFinish

variable {seed : FrameInv (Fin M)}

/-- Combine all smaller-dimensional plans with the finish at this
one frame. No uniform bound on the duration of a child is used. -/
private theorem positive_prefix (pos : 0 < M) {D : Fin M → Alphabet (r+1) → ℚ}
    {m : Fin M → ℕ} {p : Alphabet (r+1) → ℤ} {s : Store Reg}
    (h : BankFrame w m p s) (reach : BankReach seed w (r+1) D m p s)
    (hx : 0 < p (active (Alphabet r))) (sub : Timer M r)
    (ih : ∀ A l q v, BankReach seed w r A l q v → Plan bankCode w l r A q v (sub A l q v))
    (finish : Runs SystemTables.pairedFinish
      (filled (scalarStore s m D p w) m (inactiveD D) (subTarget p) w ((M+1)^r))
      (answerWord (down s w p) w (Exec.point (r+1) D m p).num) (finishTicks w limit D m p s)) :
    Prefix (handlers bankCode) (marked (tagged (down s w p) false))
      (answerWord (down s w p) w (Exec.point (r+1) D m p).num)
      (positiveTicks w limit sub D m p s) := by
  let v := scalarStore s m D p w
  let q := subTarget p
  let cells := cellTicks w sub v m (inactiveD D) q
  have scalar := child_exact h.descend.call false h.descend.range (ih _ _ _ _ (reach.scalar hx))
  have bank := h.afterScalar D
  refine scalar _ (fillTicks M r (blockTicks w r m cells) + finishTicks w limit D m p s) ?_
  refine build_exact v m (inactiveD D) q pos (next := bankCode)
    (finish := SystemTables.pairedFinish) rfl bank h.reserve cells ?_ (Then.finish finish)
  intro j hj ok k
  let u := blockFrame v m (inactiveD D) q w j
  let target := shiftedP M q j
  have frame := bank.block h.reserve (inactiveD D) j ok
  have ready := frame.call
  have call : CallReady (slotInput u m (inactiveD D) target w k) w target :=
    ⟨ready.target,ready.count,ready.width,ready.temp,ready.scratch,ready.left,
      ready.out,ready.saved,ready.result⟩
  exact child_exact call true frame.range (ih _ _ _ _ (reach.cell hx j hj ok k))

theorem visit_plan (pos : 0 < M)
    (layout : ∀ d A l q v, seed d A l q v → BankFrame w l q v)
    (close : ∀ r D m p s, BankReach seed w (r+1) D m p s → 0 < p (active (Alphabet r)) →
      Runs SystemTables.pairedFinish
        (filled (scalarStore s m D p w) m (inactiveD D) (subTarget p) w ((M+1)^r))
        (answerWord (down s w p) w (Exec.point (r+1) D m p).num) (finishTicks w limit D m p s))
    (d : ℕ) : ∀ D m p s, BankReach seed w d D m p s →
      Plan bankCode w m d D p s (visit M w limit d D m p s) := by
  induction d with
  | zero =>
    intro D m p s _
    rw [Plan,visit]
    intro root
    rfl
  | succ r ih =>
    intro D m p s reach
    rw [Plan,visit]
    refine ⟨?_,?_,?_⟩
    · intro hn root
      simp only [if_pos hn]
    · intro hz
      refine ⟨_,?_,ih _ _ _ _ (reach.zero hz)⟩
      intro root
      simp only [hz,lt_self_iff_false,↓reduceIte,subTarget]
    · intro hp
      refine ⟨_,?_,positive_prefix pos (reach.layout layout) reach hp _ ih
        (close _ _ _ _ _ reach hp)⟩
      intro root
      simp only [if_neg (not_lt_of_ge hp.le),if_neg (ne_of_gt hp)]

end HasseCounting.Stack.SampleSweep.Clock
