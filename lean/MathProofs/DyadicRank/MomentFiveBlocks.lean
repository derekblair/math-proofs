import MathProofs.DyadicRank.MomentFiveRank
import MathProofs.DyadicRank.MomentRediscoverGap

/-! When each local dictionary has at most one label, its product
term costs at most one per vertex. This makes the short port available
even with linearly many unrelated complete bipartite components. -/
noncomputable section
namespace DyadicRank.MomentFive
open Finset
open Cache.Slots.Deferred.Direct (arcCount arcCount_in arcCount_le)
open MomentFusion (plan)
open MomentLocal (quota reduced root)
open MomentRediscover (Blocks)
open MomentTicket (Cap incoming outgoing)
open MomentTwin (Undirected)
open MomentWire (Cells port)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M r : ℕ} {N : Input n} {w : Rows n p}

theorem one (h : Cap (plan N) N 1) : records N ≤ n+2*Arena.entries N := by
  have hi : (∑ a, (sources N a).card) = arcCount N := arcCount_in N
  have ho : (∑ a, (N a).toFinset.card) = arcCount N := rfl
  calc
    _ ≤ ∑ a, (1+(sources N a).card+(N a).toFinset.card) := by
      unfold records MomentTicket.issues
      refine sum_le_sum fun a _ => ?_
      obtain ⟨hl,hr⟩ := h a
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hl hr)
        ((Nat.mul_le_mul_left _ hr).trans_eq (Nat.mul_one _)))
        ((Nat.mul_le_mul_left _ hl).trans_eq (Nat.mul_one _))
    _ = n+2*arcCount N := by
      rw [sum_add_distrib,sum_add_distrib,hi,ho,sum_const,card_univ,Fintype.card_fin,
        Nat.nsmul_eq_mul,Nat.mul_one]
      omega
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (arcCount_le N)) _

theorem block_records (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hb : Blocks (MomentTrace.rows N univ univ)) : records N ≤ n+2*Arena.entries N :=
  one (MomentTicket.mixed_cap hu hn (MomentTicket.blocks hu hb))

theorem blocks (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 0 < p) (hu : Undirected N)
    (hb : Blocks (MomentTrace.rows N univ univ)) (s : Cells) :
    Priced o N M w s (2*n+1+3*Arena.entries N) := by
  have he := block_records hu hn hb
  apply priced hn hm hw hp
  unfold units
  omega

theorem bypass (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (hr : 2 ≤ r) (hu : Undirected N)
    (hb : Blocks (MomentTrace.rows N univ univ))
    (hx : r*quota n (Arena.entries N) r p < root o (reduced N M w) p)
    (ha : root o (reduced N M w) p < walks (reduced N M w))
    (hv : root o (reduced N M w) p < (plan N).volume)
    (hg : root o (reduced N M w) p < (MomentRediscover.panel (reduced N M w)).volume) :
    choose o N M w = true ∧ request o N M w = port n M p ∧
      r*quota n (Arena.entries N) r p < MomentRediscover.request o N M w ∧
      ∀ s : Cells, Priced o N M w s (2*n+1+3*Arena.entries N) := by
  have hr' : 1 ≤ r := by omega
  have he : records N ≤ quota n (Arena.entries N) r p := by
    have hi := Nat.mul_le_mul_left (Arena.entries N) hr
    have ht := Nat.le_mul_of_pos_right (n+1) (MomentGrid.scale_pos hr' hp)
    have hl := block_records hu hn hb
    unfold quota
    omega
  have hl := he.trans_lt ((Nat.le_mul_of_pos_left _ hr').trans_lt hx)
  have hc : choose o N M w = true :=
    (prefer_iff o N (reduced N M w) p).mpr
      (le_min (hl.trans hg).le (le_min (hl.trans hv).le (le_min (hl.trans ha).le hl.le)))
  have hd := (MomentRediscover.keyed o N hw ha hv hg).1
  exact ⟨hc,by rw [request,ite_eq_left hc],by omega,blocks o hn hm hw (by omega) hu hb⟩

end DyadicRank.MomentFive
