import MathProofs.HasseJump.BinarySchedule
import MathProofs.HasseJump.Preprocess

/-! # Binary recovery from order rows, binary weights and a supplied schedule -/
namespace HasseJump.Binary
open HasseTreedepth Param Finset

abbrev Job := OrderIn × Matrix
def decisions (n : ℕ) := (List.range n).product (List.range n)
def tagged (n : ℕ) (r : Matrix) : Matrix :=
  (List.range n).map fun i => (List.range n).map fun j =>
    tag (decisions n) (i,j) (weight r (i,j))

def solve (x : Job) (u : List (List State)) :=
  let n := x.1.val.1.code.N
  let q := (prepareOrder x.1).val
  takeB (decisions n).length (execute (tagged n x.2, u, q))

def answer (x : Job) := solve x (univOf (prepareOrder x.1).val)

variable {M : CostModel}

theorem pts_tagged : PTS M fun q : ℕ × Matrix => tagged q.1 q.2 := by
  have a : PTS M fun q : ((ℕ × Matrix) × ℕ) × ℕ => q.1.1 := PTS.fst.fst'
  have b : PTS M fun q : ((ℕ × Matrix) × ℕ) × ℕ => q.1.2 := PTS.fst.snd'
  have cell : PTS M fun q : ((ℕ × Matrix) × ℕ) × ℕ =>
      tag (decisions q.1.1.1) (q.1.2,q.2) (weight q.1.1.2 (q.1.2,q.2)) :=
    ((a.fst'.comp pts_decisions).pair ((b.pair PTS.snd).pair
      (PTS.getD' (PTS.getD' a.snd' b []) PTS.snd []))).comp pts_tag
  have row : PTS M fun q : (ℕ × Matrix) × ℕ =>
      (List.range q.1.1).map fun j => tag (decisions q.1.1) (q.2,j) (weight q.1.2 (q.2,j)) :=
    PTS.map₂ (PTS.range' PTS.fst.fst') cell
  exact PTS.map₂ (PTS.range' PTS.fst) row

theorem pts_padded :
    PTS M fun q : StIn × Job => solve q.2 ((List.range q.1.1.1).map allStates) := by
  have x : PTS M fun q : StIn × Job => q.2 := PTS.snd
  have o : PTS M fun q : StIn × Job => q.2.1.val := x.fst'.recode fun _ => rfl
  have n := (o.fst'.comp pts_posetCode).comp pts_N
  have r : PTS M fun q : StIn × Job => (prepareOrder q.2.1).val :=
    (x.fst'.comp pts_prepareOrder).recode fun _ => rfl
  exact pts_takeB (PTS.length' (n.comp pts_decisions))
    ((((n.pair x.snd').comp pts_tagged).pair ((PTS.fst.comp pts_univP).pair r)).comp pts_execute)

theorem post_time (M : CostModel) {A : Type} [Code A] (post : Job → List Bool → A)
    (hp : PTS M fun q : StIn × Job =>
      post q.2 (solve q.2 ((List.range q.1.1.1).map allStates))) :
    ∃ (t : Job → ℕ) (C E : ℕ), M.Runs (fun x => post x (answer x)) t ∧
      ∀ x, t x ≤ C * ((Q (orderDepth x.1 + 2) + 1) * (csize x + 1)) ^ E := by
  have r : PTS M fun x : Job => (prepareOrder x.1).val :=
    (PTS.fst.comp pts_prepareOrder).recode fun _ => rfl
  have hD : PTS M fun x : Job => orderDepth x.1 + 2 :=
    (pts_maxList (PTS.map₂ (F := fun _ p => p.2.length) r.snd'
      (PTS.length' PTS.snd.snd'))).add (PTS.const 2) |>.of_eq fun _ => rfl
  have hA : PTS M fun x : Job => (orderDepth x.1 + 2 + 4, 2 * (orderDepth x.1 + 2) + 4) :=
    (hD.add (PTS.const 4)).pair (((PTS.const 2).mul hD).add (PTS.const 4))
  obtain ⟨t1, hr1, C1, e1, hC1⟩ := hD.1
  obtain ⟨tA, hrA, CA, eA, hCA⟩ := hA.1
  obtain ⟨v, hv⟩ := M.ident (α := Job)
  obtain ⟨tp, g, ⟨Cg, eg, hCg⟩, hrp, hbp⟩ := runs_powF (M := M)
  obtain ⟨tU, hrU, CU, eU, hCU⟩ := hp.1
  let d (x : Job) := orderDepth x.1 + 2
  let y (x : Job) : StIn := ⟨(d x, powF (d x + 4) (2*d x+4)), (powF_eq _ _).symm.le⟩
  have hy := M.recode (M.pair hr1 (M.comp hrA hrp)) (g := y) fun _ => rfl
  have hfin := M.comp (M.pair hy hv) hrU
  refine ⟨_, C1 + CA + Cg * 4 ^ eg + v + CU * 6 ^ eU, e1+eA+eg+eU, hfin, fun x => ?_⟩
  let P := Q (d x)
  let W := (P + 1) * (csize x + 1)
  let E := e1+eA+eg+eU
  have hd : d x + 4 ≤ P := le_Q _
  have hz : csize x + 1 ≤ W := Nat.le_mul_of_pos_left _ (by omega)
  have hp : P + 1 ≤ W := Nat.le_mul_of_pos_right _ (by omega)
  have hw : 1 ≤ W := by omega
  have b1 : t1 x ≤ C1 * W ^ E := (hC1 x).trans (le_mul_pow hw hz (by omega))
  have ba : tA x ≤ CA * W ^ E := (hCA x).trans (le_mul_pow hw hz (by omega))
  have bv : v ≤ v * W ^ E := Nat.le_mul_of_pos_right _ (Nat.pow_pos hw)
  have bp : tp (d x+4, 2*d x+4) ≤ Cg * 4^eg * W^E := by
    refine (hbp _).trans ((hCg _).trans ?_)
    change Cg * (P + (d x + 4) + (2*d x+4) + 1)^eg ≤ _
    apply le_trans (Nat.mul_le_mul_left Cg (Nat.pow_le_pow_left
      (show P + (d x + 4) + (2*d x+4) + 1 ≤ 4*W by omega) eg))
    rw [mul_pow, ← mul_assoc]
    exact le_mul_pow hw le_rfl (by omega)
  have bu : tU (y x,x) ≤ CU * 6^eU * W^E := by
    have cy : csize (y x) = d x + 1 + (P+1) + 1 := by
      change csize (d x, powF (d x+4) (2*d x+4)) = _
      rw [csize_prod, csize_nat, csize_nat, powF_eq]
      rfl
    refine (hCU _).trans ?_
    rw [csize_prod, cy]
    apply le_trans (Nat.mul_le_mul_left CU (Nat.pow_le_pow_left
      (show d x + 1 + (P+1) + 1 + csize x + 1 + 1 ≤ 6*W by omega) eU))
    rw [mul_pow, ← mul_assoc]
    exact le_mul_pow hw le_rfl (by omega)
  change t1 x + (tA x + tp (d x+4, 2*d x+4)) + v + tU (y x,x) ≤
    (C1 + CA + Cg * 4 ^ eg + v + CU * 6 ^ eU) * W^E
  simp only [Nat.add_mul]
  omega

theorem answer_time (M : CostModel) :
    ∃ (t : Job → ℕ) (C E : ℕ), M.Runs answer t ∧
      ∀ x, t x ≤ C * ((Q (orderDepth x.1 + 2) + 1) * (csize x + 1)) ^ E :=
  post_time M (fun _ r => r) pts_padded

end HasseJump.Binary
