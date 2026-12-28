import MathProofs.DyadicRank.MomentTicketExtension
import MathProofs.DyadicRank.MomentLevelAddressCompare

/-! Follow one vertex down the order. Each sibling contributes
only full rows extending a trace containing the vertex. -/
noncomputable section
namespace DyadicRank.MomentTicket
open Finset
open MomentTrace (Width onCuts)
open Route (Input)
variable {n d q c : ℕ} {N : Input n} {vs : List (Fin n)} {a : Fin n}

def Controlled (N : Input n) (c : ℕ) : ℕ → List (Fin n) → Prop
  | 0, _ => True
  | d+1, vs =>
    Few N c (left vs).toFinset (right vs).toFinset ∧
    Few N c (right vs).toFinset (left vs).toFinset ∧
    Controlled N c d (left vs) ∧ Controlled N c d (right vs)

theorem path (hn : ∀ x, x ∉ N x) (hd : vs.length ≤ 2^d)
    (hw : Width N q d vs) (hc : Controlled N c d vs) (ha : a ∈ vs.toFinset) :
    (incident N vs.toFinset a).card ≤ d*(q*c) := by
  induction d generalizing vs with
  | zero =>
    have hs : vs.toFinset.card ≤ 1 := vs.toFinset_card_le.trans (by simpa using hd)
    have hz : incident N vs.toFinset a = ∅ := by
      ext Y
      simp only [notMem_empty,iff_false]
      intro hY
      obtain ⟨x,hx,_⟩ := mem_image.mp hY
      obtain ⟨hl,he⟩ := mem_filter.mp hx
      have heq := card_le_one.mp hs x hl a ha
      subst x
      exact hn a he
    simp [hz]
  | succ d ih =>
    rw [pow_succ] at hd
    have hl : (left vs).length ≤ 2^d := by simp only [left,List.length_take]; omega
    have hr : (right vs).length ≤ 2^d := by simp only [right,List.length_drop]; omega
    rw [Width,onCuts] at hw
    rw [Controlled] at hc
    obtain ⟨fx,fy,fl,fr⟩ := hc
    obtain ⟨wx,wy,wl,wr⟩ := hw
    rw [← MomentLevel.halves_union vs] at ha ⊢
    rw [incident_union,Nat.succ_mul]
    refine (card_union_le _ _).trans ?_
    rcases mem_union.mp ha with h|h
    · exact Nat.add_le_add (ih hl wl fl h) (across fy wy h)
    · exact (Nat.add_le_add (across fx wx h) (ih hr wr fr h)).trans_eq (Nat.add_comm _ _)

theorem order_cap (o : Order (Fin n)) (hu : MomentTwin.Undirected N) (hn : ∀ x, x ∉ N x)
    (hw : Width N q (depth o) o.vertices) (hc : Controlled N c (depth o) o.vertices) :
    Cap (MomentFusion.plan N) N (depth o*(q*c)) := by
  apply mixed_cap hu hn
  apply rows_cap hu
  intro a
  rw [incident_full hu,← o.covers]
  exact path hn (Nat.le_pow_clog (by decide : 1 < 2) _) hw hc (List.mem_toFinset.mpr (o.mem a))

end DyadicRank.MomentTicket
