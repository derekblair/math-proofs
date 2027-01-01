import MathProofs.DyadicRank.MomentDuoRun

/-! Separate the cells that may be changed from the extra reach
needed to read the prime seed. This gives a statement about the
original suffix at the request even for the two-call program. -/
noncomputable section
namespace DyadicRank.MomentDuo
open MomentIsland (side test)
open MomentWire (Cells port seedBits answerBits)
open MomentSplice (edge)
open MomentReuse (Keeps)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

theorem five_request (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    MomentFive.request o N M w = max (MomentFive.boundary o N M w) (port n M p) := by
  simp only [MomentFive.request,MomentFive.boundary,MomentRediscover.request,
    MomentRediscover.boundary,MomentFusion.demand,MomentFusion.boundary,MomentChoice.request]
  split_ifs <;> omega

theorem reach (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :
    let Y := answerBits n M p
    let S := seedBits n M p
    request o N M w = max (max (boundary o N M w) Y) (if test N (side o) then Y+S else S) := by
  simp only [request,boundary,five_request,capacity,edge,port]
  split_ifs <;> omega

theorem short_pair (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (ht : test N (side o) = true)
    (hl : MomentFive.boundary o (half o N false) M w = 0)
    (hr : MomentFive.boundary o (half o N true) M w = 0) :
    request o N M w = answerBits n M p + port n M p ∧
      boundary o N M w = 2*answerBits n M p := by
  simp only [request,boundary,ite_eq_left ht,five_request,hl,hr,capacity,edge]
  omega

theorem tail (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (s : Cells) (hs : request o N M w ≤ s.length) :
    ∃ z, (run o N M w s).1 = some z ∧ Keeps (request o N M w) s z.tape := by
  obtain ⟨z,he,_,_,_,hk⟩ := (run_spec o N hn M w hm hw hp s).2.1 hs
  have hl : max (boundary o N M w) (answerBits n M p) ≤ request o N M w := by
    rw [reach]
    exact le_max_left _ _
  exact ⟨z,he,hk.size,fun j hj => hk.tail j (hl.trans hj)⟩

end DyadicRank.MomentDuo
