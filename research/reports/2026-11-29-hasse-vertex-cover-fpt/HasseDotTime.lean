import HasseDotNumerator
import HasseWordBudget

/-! The number of slots, multiplicity mass and column index are
parameter bounded. Each slot takes quadratic time in the word width. -/
namespace HasseCounting.Stack.SampleSweep.Dot
open HasseVertexCoverFPT Routines CoMoMActualStep
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def sizeCap (h : ℕ) := 4*h+2 + types (2*h)

private def entryCap (w T : ℕ) :=
  2^11*(T+2)^2*(T+1)^2*(T+1)*(w+2)^2 + (2^8*(T+1)^2*(T+1)^2*(w+2)^2 +
    (7*(w+1)+7+mulCost (w+1) + (8*(w+1)+8)))

private def major (w T : ℕ) :=
  let a := entryCap w T + (multiplicityCost w T T + productCost (w+1))
  let b := a + (originCost w T + productCost (w+1))
  let c := b + (8*(w+1)+8 + (2*(w+1)+2))
  3*(w+1)+2 + (T*(c+1)+T+2 + (2*(w+1)+2))

def cap (w T : ℕ) := 2^14*(T+2)^6*(w+2)^2

private theorem major_le (w T : ℕ) : major w T ≤ cap w T := by
  unfold major entryCap multiplicityCost originCost productCost Records.readCost mulCost Mul.ticks cap
  dsimp only
  poly_le

theorem cost_le {h M p S T : ℕ} (w : ℕ) (hh : h ≤ T) (hm : M ≤ T)
    (hp : p ≤ T) (hs : S ≤ T) : cost w h M p S ≤ cap w T := by
  have ea : Layout.acceptCost w h M p ≤ 2^11*(T+2)^2*(T+1)^2*(T+1)*(w+2)^2 :=
    (Points.bound_acceptCost w h M p).trans (by gcongr)
  have eb : Layout.powCost w M p ≤ 2^8*(T+1)^2*(T+1)^2*(w+2)^2 :=
    (Points.bound_powCost w M p).trans (by gcongr)
  have entry : entryCost w h M p ≤ entryCap w T :=
    Nat.add_le_add ea (Nat.add_le_add eb le_rfl)
  refine le_trans ?_ (major_le w T)
  unfold cost sumCost stepCost termCost weightCost major multiplicityCost originCost Records.readCost
  dsimp only
  gcongr

def factor (h : ℕ) := 2^14*(sizeCap h+2)^6

theorem factor_prim : Nat.Primrec factor := by
  unfold factor sizeCap types
  have ident : Nat.Primrec (fun x => x) := Nat.Primrec.id
  with_reducible repeat' first
    | exact Nat.Primrec.const _
    | exact ident
    | apply plus
    | apply HasseCounting.times
    | apply power

noncomputable def budget : LocalBudget :=
  LocalBudget.quadratic factor factor_prim (by
    intro i j le
    unfold factor sizeCap types
    gcongr)

theorem bounded (I : Input) (j t : ℕ) (ht : t ∈ Reader.retained I)
    (rest : List ℕ) (out : List Bool) {r D m P s}
    (reach : BankReach (BankSeed I j t rest out) (width I - 1) (r+1) D m P s)
    (l : ℕ) (zeta : Slot (Points.order I j) → ℤ)
    (hz : ∀ k, D k (active (CoMoMRecursiveEvaluator.Alphabet r)) = zeta k) :
    DotNumerator program (budget.time I) (width I - 1) l D m P s zeta := by
  let h := (Exec.core I).length
  have hm : HasseFixedCoreCount.bound (Points.order I j) ≤ 2*h+2 := by
    unfold HasseFixedCoreCount.bound
    exact le_of_eq (by rw [show (Points.order I j).length = h from Points.pick_length I j])
  have layout := reach.layout (by
    intro d A k q v seeded
    cases seeded
    exact rootBankFrame I j t rest out)
  have data := sampleData_of_reach I j t rest out reach
  obtain ⟨_,_,ready⟩ := sampleFrameReady I j t ht rest out reach
  have dim : r+1 ≤ types (2*h) := ready.dim
  have mass : (List.ofFn m).sum ≤ sizeCap h := by
    rw [List.sum_ofFn]
    exact (Nat.le_add_right _ _).trans ready.copies
  have le := cost_le (h := h) (M := HasseFixedCoreCount.bound (Points.order I j))
    (p := r) (T := sizeCap h) (width I - 1) (by unfold sizeCap; omega) (by unfold sizeCap; omega)
    (by unfold sizeCap; omega) mass
  have run := dotNumerator_runs layout data hm l zeta hz
  unfold DotNumerator at run ⊢
  exact RunsLE.mono run le

end HasseCounting.Stack.SampleSweep.Dot
