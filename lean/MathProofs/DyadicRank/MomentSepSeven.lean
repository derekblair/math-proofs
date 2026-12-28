import MathProofs.DyadicRank.MomentSepWriter

/-! Three cases for a source in the separator. For a source
outside it, test just whether the target is on the opposite
side. No split by middle role is needed. -/
noncomputable section
namespace DyadicRank.MomentSep
open Route (Input)
open Sieve Sieve.Pinned
variable {n M p : ℕ} {N : Input n} {w : Rows n p} {S : Finset (Fin n)} {f : Flag n}

def central (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n)) (f : Flag n)
    (M : ℕ) (w : Rows n p) :=
  join (call o (star N S) M (box w (hub S) (hub S)))
    (join (call o (side N S f false) M (box w (hub S) (outer S f false)))
      (call o (side N S f true) M (box w (hub S) (outer S f true))))

def lateral (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n)) (f : Flag n)
    (M : ℕ) (w : Rows n p) (b : Bool) :=
  join (call o (side N S f b) M (box w (outer S f b) (inner S f b)))
    (call o (star N S) M (box w (outer S f b) (outer S f (!b))))

def seven (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n)) (f : Flag n)
    (M : ℕ) (w : Rows n p) :=
  join (central o N S f M w) (join (lateral o N S f M w false) (lateral o N S f M w true))

theorem central_good (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hc : Closed N S f)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    Good N (box w (hub S) allV) (central o N S f M w) :=
  join_good (small_box hw _ _) (split_target N w (hub S) (partition_all S))
    (restrict_good o (star_loopless hn S) hm hw hp (between_hubs N S))
    (join_good (small_box hw _ _) (split_target N w (hub S) (partition_away S f))
      (restrict_good o (side_loopless hn S f false) hm hw hp (from_hub hc false))
      (restrict_good o (side_loopless hn S f true) hm hw hp (from_hub hc true)))

theorem lateral_good (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hc : Closed N S f)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) (b : Bool) :
    Good N (box w (outer S f b) allV) (lateral o N S f M w b) :=
  join_good (small_box hw _ _) (split_target N w (outer S f b) (partition_inner S f b))
    (restrict_good o (side_loopless hn S f b) hm hw hp (from_outer hc b))
    (restrict_good o (star_loopless hn S) hm hw hp (across hc b))

theorem seven_good (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hc : Closed N S f)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    Good N w (seven o N S f M w) := by
  have he := split_source N w allV (partition_all S)
  rw [full_box] at he
  exact join_good hw he (central_good o hn hc hm hw hp)
    (join_good (small_box hw _ _) (split_source N w allV (partition_away S f))
      (lateral_good o hn hc hm hw hp false) (lateral_good o hn hc hm hw hp true))

end DyadicRank.MomentSep
