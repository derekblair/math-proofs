import HasseReadIndices

/-! Charge both decoders at a common bound. Apart from the population
sum, all of this work depends on the core length alone. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open HasseVertexCoverFPT
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000

def suspendCost (M r : ℕ) := 2*(r*M+r)+2 + 2*(r*(2*(r*M)+4)+r+2)

def indexCap (M r N : ℕ) :=
  suspendCost M r + columnCost M r N +
    saveCost M r + setupCost M r N + (decodeCost M r (M+r)+1) + (3*(M+r)+3)

theorem decodeCost_mono {M r d M' r' d' : ℕ} (hm : M ≤ M') (hr : r ≤ r') (hd : d ≤ d') :
    decodeCost M r d ≤ decodeCost M' r' d' := by
  unfold decodeCost splitCost findCost sweepTime findStepCost keepCost rankCost
    offsetScanCost digitCost testCost
  gcongr <;> omega

theorem indexCap_mono {M r N M' r' N' : ℕ} (hm : M ≤ M') (hr : r ≤ r') (hn : N ≤ N') :
    indexCap M r N ≤ indexCap M' r' N' := by
  have hc := decodeCost_mono hm hr hm
  have hq := decodeCost_mono hm hr (Nat.add_le_add hm hr)
  unfold indexCap columnCost suspendCost saveCost setupCost
  gcongr

def indexFactor (h : ℕ) := indexCap (4*h+2) (types (2*h)) (orderCap h)

theorem indexFactor_prim : Nat.Primrec indexFactor := by
  unfold indexFactor indexCap columnCost suspendCost saveCost setupCost decodeCost splitCost
    findCost sweepTime findStepCost keepCost rankCost offsetScanCost digitCost testCost
    orderCap HasseCounting.width types
  have ident : Nat.Primrec (fun x => x) := Nat.Primrec.id
  with_reducible repeat' first
    | exact Nat.Primrec.const _
    | exact ident
    | apply plus
    | apply HasseCounting.times
    | apply power

theorem indexFactor_mono : Monotone indexFactor := by
  intro a b hab
  apply indexCap_mono
  · omega
  · unfold types
    gcongr
  · unfold orderCap HasseCounting.width types
    gcongr

theorem index_bound {M r h : ℕ} (hm : M ≤ 4*h+2) (hr : r ≤ types (2*h)) (c : ℕ) :
    suspendCost M r + bothCost M r (order M r) ≤ indexFactor h ∧
    suspendCost M r + rightCost M r (order M r) c ≤ indexFactor h + c := by
  have hn := order_le hm hr (columnIndex M r).symm
  have le := indexCap_mono hm hr hn
  have step := decodeCost_mono (Nat.sub_le M 1) (le_refl r) (le_refl (M+r))
  unfold indexFactor bothCost rightCost rowCost
  unfold indexCap at le ⊢
  constructor <;> omega

noncomputable def indexBudget : LocalBudget where
  time I := indexFactor (Exec.core I).length
  degree := 0
  factor k := indexFactor (2*k)
  prim := indexFactor_prim.comp (HasseCounting.times (Nat.Primrec.const 2) Nat.Primrec.id)
  bound := by
    intro I k hk
    rw [pow_zero,Nat.mul_one]
    apply indexFactor_mono
    rw [(Exec.core_perm I).length_eq,Finset.length_toList]
    exact chosen_le hk

end HasseCounting.Stack.SampleSweep.SystemTables
