import MathProofs.DyadicRank.MomentChoiceOutput
import MathProofs.DyadicRank.MomentDenseGap

/-! The very same jobs for which filtered sizing exceeded r times
the quota now enter the template without generating keyed syntax. -/
noncomputable section
namespace DyadicRank.MomentChoice
open MomentLocal (root mass letters mass_pos reduced quota filtered)
open MomentDense (host)
open MomentWire (Cells port)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p r : ℕ}

theorem root_power (o : Order (Fin n)) (N : Input n) (p : ℕ) (hn : 2 ≤ n) :
    letters N o.vertices ^ (2+p) ≤ root o N p := by
  unfold root
  cases hd : depth o with
  | zero =>
    have h : o.vertices.length ≤ 2^depth o := Nat.le_pow_clog (by decide) _
    rw [hd,pow_zero,Arena.length_eq] at h
    omega
  | succ d =>
    have he : MomentTrace.extra (2+p-1) = 2+p := by
      unfold MomentTrace.extra
      split <;> omega
    rw [mass,he]
    refine le_trans ?_ (le_max_right _ _)
    exact Nat.le_mul_of_pos_right _ ((mass_pos N _ _ _).trans (Nat.le_add_right _ _))

theorem dense_choice (o : Order (Fin (2*r))) {f : Fin (2*r) → Fin (2*r)}
    (hf : MomentObstruction.Paired f (left o.vertices).toFinset (right o.vertices).toFinset)
    (hr : 2 ≤ r) (hp : 1 ≤ p) :
    (survey o (host f) p).1 = true := by
  obtain ⟨hl,ht,hd⟩ := shores o.nodup
  have h₁ : (left o.vertices).toFinset.card = r := by
    rw [List.toFinset_card_of_nodup hl,left,List.length_take,Arena.length_eq]
    omega
  have h₂ : (right o.vertices).toFinset.card = r := by
    rw [List.toFinset_card_of_nodup ht,right,List.length_drop,Arena.length_eq]
    omega
  have hb : letters (host f) o.vertices = 2*r+1 := by
    rw [letters,MomentDense.palette hd (by omega) (by omega) hf,h₁,h₂,two_mul]
  apply (choose_iff _ _ _).mpr
  refine (walks_bound _).trans (le_trans ?_ (root_power o (host f) p (by omega)))
  rw [hb,show 2*r*(2*r)*(2*r) = (2*r)^3 by ring]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

set_option maxHeartbeats 1200000 in
theorem bypass (o : Order (Fin (2*r))) (hp : 3 ≤ p) (hu : p ≤ 2*r-2) :
    ∃ f : Fin (2*r) → Fin (2*r),
      bounded (Sparse.host (host f)) r (depth o) o.vertices ∧
      ∀ (M : ℕ) (w : Rows (2*r) p), 1 ≤ M → (∀ j, small M (w j)) → (∀ j x, w j x ≠ 0) →
        demand o (host f) M w = port (2*r) M p ∧ Bound o (host f) M w r 4 ∧
        ∀ s t : Cells, r*quota (2*r) (Arena.entries (host f)) r p <
          (filtered o (host f) M w s t).2 := by
  obtain ⟨f,hf,hn,_,hb,_,hg⟩ := MomentDense.filtered_gap o hp hu
  refine ⟨f,hb,fun M w hm hw hz => ?_⟩
  obtain ⟨he,ht⟩ := hg M w hw hz
  refine ⟨?_,half o hn hm hw (by omega) hp (by omega),ht⟩
  rw [demand,he,request,work,ite_eq_left (dense_choice o hf (by omega) (by omega)),
    max_eq_right (Nat.zero_le _)]

end DyadicRank.MomentChoice
