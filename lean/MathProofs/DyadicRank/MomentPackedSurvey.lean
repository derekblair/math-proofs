import MathProofs.DyadicRank.MomentPackedSpace
import MathProofs.DyadicRank.MomentIslandRows

/-! The smaller survey interval suffices for the initial input and
for either padded side. Lookup data beyond that interval survives
even the two successive surveys of a live split. -/
noncomputable section
namespace DyadicRank.MomentPacked
open Batch (bits)
open MomentIsland (part)
open MomentLocal (reduced)
open MomentScout (read score minimum_eq front_le moves_le rate)
open MomentTrial (Runs base survey Colour quotePair checkBid)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

set_option maxHeartbeats 1200000 in
theorem read_room (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hw : ∀ j, small M (w j)) :
    Runs (room n p) (read o N M w) (score o N M w) (survey N M p) := by
  intro s hs
  have hg : (MomentPrune.build N M w).1 = reduced N M w := (MomentPrune.build_spec N hw).1
  have ht := space o (reduced N M w) p (MomentPrune.loopless _ hn)
  obtain ⟨hv,hk,_⟩ := MomentResident.scan_spec o (reduced N M w) p (ht.trans hs)
  have hb : n+1 ≤ base N := Nat.le_add_right _ _
  have he : Arena.entries N ≤ base N := Nat.le_add_left _ _
  have hmoves := moves_le o (reduced N M w) p _ hb (ht.trans hs)
  have hf := (Nat.le_add_right _ _).trans (MomentFusion.setup_bound o N hw hb he)
  dsimp only [MomentScout.read]
  rw [hg,hv,survey,rate,Nat.mul_add,Nat.mul_add]
  exact ⟨minimum_eq o N M w,⟨hk.size,fun j hj => hk.tail j (ht.trans hj)⟩,
    Nat.add_le_add (Nat.add_le_add (front_le N M w) hmoves) hf⟩

theorem quote_room (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hw : ∀ j, small M (w j)) (f : Colour n) :
    Runs (room n p) (quotePair o N M w f) (MomentTrial.charge o N M w f) (2*survey N M p) := by
  have he := MomentIsland.entries N f
  rw [quotePair,MomentTrial.charge]
  split
  · refine Runs.raise (c := survey (part N f false) M p + (survey (part N f true) M p + 0)) ?_ ?_
    · apply Runs.next (read_room o _ (MomentIsland.loopless hn f false) w hw)
      apply Runs.next (read_room o _ (MomentIsland.loopless hn f true) w hw)
      exact MomentTrial.sends _ _ _
    · unfold survey
      rw [Nat.add_zero,← Nat.add_mul,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by unfold base; omega)
  · exact (read_room o N hn w hw).raise (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))

theorem check_room (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hw : ∀ j, small M (w j)) (f : Colour n) :
    Runs (room n p) (checkBid o N M w f) (f,MomentTrial.charge o N M w f)
      (6*n+(2*survey N M p+0)) := by
  unfold checkBid
  apply Runs.next (MomentTrial.switches f (show n ≤ room n p from Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  apply Runs.next (quote_room o N hn w hw f)
  exact MomentTrial.sends _ _ _

end DyadicRank.MomentPacked
