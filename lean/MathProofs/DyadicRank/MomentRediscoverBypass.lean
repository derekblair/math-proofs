import MathProofs.DyadicRank.MomentRediscoverRank
import MathProofs.DyadicRank.MomentFusionGap

/-! If the survivors are themselves symmetric and cross a single
cut, no mask expansion is needed on their alphabet. Compare with
the earlier forced keyed choice under the counts of Section 290. -/
noncomputable section
namespace DyadicRank.MomentRediscover
open Finset
open MomentLocal (quota root reduced)
open MomentTwin (Undirected)
open MomentWire (port Cells)
open MomentObstruction (alphabet)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p r M : ℕ} {N G : Input n} {w : Rows n p} {L T : Finset (Fin n)}

theorem symmetric_volume (hu : Undirected G) (ha : Across G L T) :
    (panel G).volume ≤ (alphabet G L T).card^2*(n+1) := by
  have hx (x : Fin n) : (G x).toFinset ∈ alphabet G L T := by
    rcases ha x with ⟨hs,ht,_⟩|⟨hs,ht,_⟩
    · exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr
        ⟨x,hs,inter_eq_left.mpr ht⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr
        ⟨x,hs,inter_eq_left.mpr ht⟩))
  have hy (x : Fin n) : sources G x ∈ alphabet G L T := by rw [hu.column]; exact hx x
  rw [volume,MomentTwin.Maps.volume,sq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (left_count hx) (right_count hy))

theorem block_budget (e : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (he : n*(2*r+1)^p ≤ e) (hu : Undirected G) (ha : Across G L T)
    (hb : (alphabet G L T).card ≤ 2*r+1) :
    (panel G).volume ≤ quota n e r p := by
  have hm : 2*(2*r+1)^2 ≤ (2*r+1)^p := by
    refine le_trans ?_ (Nat.pow_le_pow_right (Nat.succ_pos (2*r)) hp)
    rw [pow_succ (2*r+1) 2,Nat.mul_comm 2 ((2*r+1)^2)]
    exact Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ (2*r+1)^2*(2*n) := (symmetric_volume hu ha).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left hb 2) (by omega))
    _ = n*(2*(2*r+1)^2) := by ring
    _ ≤ e := (Nat.mul_le_mul_left _ hm).trans he
    _ ≤ _ := (MomentLocal.quota_base n e hr hp).2

theorem bypass (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (hu : (panel (reduced N M w)).volume ≤ quota n (Arena.entries N) r p)
    (hx : r*quota n (Arena.entries N) r p < root o (reduced N M w) p)
    (ha : root o (reduced N M w) p < walks (reduced N M w))
    (hb : root o (reduced N M w) p < (MomentFusion.plan N).volume) :
    request o N M w = port n M p ∧
      r*quota n (Arena.entries N) r p < MomentFusion.demand o N M w ∧
      ∀ s : Cells, Priced o N M w s r 3 := by
  have hv := hu.trans_lt ((Nat.le_mul_of_pos_left _ hr).trans_lt hx)
  have he : choose o N M w = true :=
    (prefer_iff o N (reduced N M w) p).mpr (le_min (hv.trans hb).le (le_min (hv.trans ha).le hv.le))
  have hd := (MomentFusion.key_lower o N hw ha hb).1
  have hz := open_units (N := N) (M := M) (w := w) (c := 1) o hr hp
    (by rw [Nat.one_mul]; exact hu)
  exact ⟨by rw [request,ite_eq_left he],by omega,fun s => of_units hn hm hw hp hz s⟩

end DyadicRank.MomentRediscover
