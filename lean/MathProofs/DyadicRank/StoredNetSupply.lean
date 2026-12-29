import MathProofs.DyadicRank.StoredNetCache
import MathProofs.DyadicRank.StoredFastBudget

/-! No program witness is chosen. The builder receives the field
width and ordered host, with rank used only in the estimate. -/
noncomputable section
namespace DyadicRank.StoredNet
open Finset
open Route (Input)
open StoredJet (Site)
open MomentLocal (quota quota_base)
variable {n p r q b : ℕ} {N : Input n}

def allowance (n p b : ℕ) := 20*StoredFast.factor (Route.height n) p b + 2

theorem terms_eq (hn : ∀ x, x ∉ N x) (v : Site n p → Coeff q) :
    rect (terms N v) univ univ = StoredBuild.freeTerm N v := by
  rw [StoredBuild.free_eq,rect]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold terms
  exact congrArg (_ * ·) (prod_congr rfl fun i _ =>
    StoredJet.step N hn (fun z => v (.inr i,z)) x y)

theorem root_price (o : Order (Fin n)) (N : Input n) (b : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    20*treePrice N p ((depth o+2)*r) b (depth o) o.vertices+2 ≤
      quota n (Arena.entries N) r p * allowance n p b := by
  have hu := (Nat.succ_pos n).trans_le (quota_base n (Arena.entries N) hr hp).1
  rw [treePrice,o.covers,Arena.length_eq]
  refine (Nat.add_le_add (Nat.mul_le_mul_left 20 (StoredFast.root_bound o N b hr hp))
    (Nat.le_mul_of_pos_left 2 hu)).trans_eq ?_
  rw [allowance,Arena.depth_eq]
  ring

set_option maxHeartbeats 1800000 in
theorem supplies (n b : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    StoredPad.Supplies (builder n p b) r (allowance n p b) b := by
  intro o N hn ha q hq ho
  letI : Fact q.val.Prime := ⟨q.property⟩
  have hd : 0+(depth o+1)*r+1 ≤ (depth o+2)*r := by
    rw [Nat.succ_mul (depth o+1)]
    omega
  obtain ⟨hv,hc,he⟩ := visit hq ho hp (by omega : 1 ≤ (depth o+2)*r)
    N (depth o) o.vertices 0 (fun _ => []) o.nodup (Nat.le_pow_clog (by decide) _) ha hd
    (fun _ _ _ h => (List.not_mem_nil h).elim)
  have hl := (Nat.add_le_add_right hc 2).trans (root_price o N b hr hp)
  simp only [builder,compile_eq]
  obtain ⟨_,hs,hlen,hk⟩ := program_spec _ hv 0
  refine ⟨?_,hs,hlen.trans_le hl,hk.trans_le ((Nat.le_succ _).trans hl)⟩
  intro v
  have ht : StoredBuild.Outside N v o.vertices.toFinset 0 (fun _ => []) := by
    rw [o.covers]
    intro z
    refine ⟨le_rfl,?_⟩
    intro x _ y _
    simp [Hier.entry,StoredBuild.readCols,StoredBuild.walk]
  have hx := he v ht
  rw [o.covers] at hx
  have hw := (program_spec _ hv v).1 (Tape.Formula.initial _ v) (fun _ => rfl)
  exact hw.2.trans (hx.trans (terms_eq hn v))

end DyadicRank.StoredNet
