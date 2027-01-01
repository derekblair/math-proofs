import HasseRowDot
import HasseDotTime

/-! Moving the prefix of a level costs at most a parameter-dependent
multiple of the word length. The sum retains its quadratic bound. -/
namespace HasseCounting.Stack.SampleSweep.Dot
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

private def access (M r w : ℕ) :=
  let N := (M+1)^r
  rankCost M r + exposeCost N M (w+1) + (2*(N*M*(w+1))+2 + (N+1))

private theorem access_le (M r w : ℕ) : access M r w ≤ access M r 0 * (w+2)^2 := by
  unfold access exposeCost Layout.mulUCost
  dsimp only
  generalize rankCost M r = c
  poly_le

private theorem access_mono {M r T : ℕ} (hm : M ≤ T) (hr : r ≤ T) :
    access M r 0 ≤ access T T 0 := by
  unfold access rankCost offsetScanCost testCost digitCost exposeCost Layout.mulUCost
  dsimp only
  gcongr <;> omega

def rowFactor (h : ℕ) := access (sizeCap h) (sizeCap h) 0 + factor h

theorem rowFactor_prim : Nat.Primrec rowFactor := by
  unfold rowFactor
  refine plus ?_ factor_prim
  unfold access rankCost offsetScanCost testCost digitCost exposeCost Layout.mulUCost sizeCap types
  dsimp only
  have ident : Nat.Primrec (fun x => x) := Nat.Primrec.id
  with_reducible repeat' first
    | exact Nat.Primrec.const _
    | exact ident
    | apply plus
    | apply HasseCounting.times
    | apply power

theorem rowFactor_mono : Monotone rowFactor := by
  intro i j le
  have h : sizeCap i ≤ sizeCap j := by unfold sizeCap types; gcongr
  unfold rowFactor
  refine Nat.add_le_add ?_ (by unfold factor; gcongr)
  unfold access rankCost offsetScanCost testCost digitCost exposeCost Layout.mulUCost
  dsimp only
  gcongr <;> omega

noncomputable def rowBudget : LocalBudget :=
  LocalBudget.quadratic rowFactor rowFactor_prim rowFactor_mono

theorem offsetCost_le {h M r S : ℕ} (w : ℕ) (hm : M ≤ sizeCap h)
    (hr : r ≤ sizeCap h) (hs : S ≤ sizeCap h) :
    offsetCost w h M r S ≤ rowFactor h * (w+2)^2 := by
  have a := (access_le M r w).trans (Nat.mul_le_mul_right _ (access_mono hm hr))
  have b : cost w h M r S ≤ factor h * (w+2)^2 :=
    cost_le w (by unfold sizeCap; omega : h ≤ sizeCap h) hm hr hs
  rw [rowFactor,Nat.add_mul]
  refine le_trans (le_of_eq ?_) (Nat.add_le_add a b)
  unfold offsetCost access
  dsimp only
  omega

end HasseCounting.Stack.SampleSweep.Dot
