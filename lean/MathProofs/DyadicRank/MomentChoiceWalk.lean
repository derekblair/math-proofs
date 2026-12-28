import MathProofs.DyadicRank.MomentReuseRank
import MathProofs.DyadicRank.MomentChoiceSurvey

/-! For the template route the tape supplies the prime word and
receives the signed result. Template workspace remains logical. -/
noncomputable section
namespace DyadicRank.MomentChoice
open Cache.Slots.Deferred.Direct (outputBits writeTemplate writeTemplate_spec)
open MomentWire (Cells Result port probe probe_eq seed seedBits flush flush_eq)
open MomentReuse (Answer Keeps flush_stored)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

abbrev Reply (n M p : ℕ) := Option (Result (outputBits n M p+1)) × ℕ

def walk (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) : Reply n M p :=
  let a := probe (port n M p) s
  if a.1 then
    let z := seed n M p s
    let x := writeTemplate PrimeTable.framedTree N M w z.1
    let y := flush ((2+p)*n) x.1 s
    (some {y with cost := x.2+(z.2+y.cost)},a.2+(x.2+(z.2+y.cost)))
  else (none,a.2)

theorem walk_iff (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :
    (walk N M w s).1 ≠ none ↔ port n M p ≤ s.length := by
  by_cases h : port n M p ≤ s.length <;> simp [walk,(probe_eq (port n M p) s).1,h]

set_option maxHeartbeats 1000000 in
theorem walk_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (s : Cells) :
    let y := walk N M w s
    (port n M p ≤ s.length → Answer N M w s 0 y.1) ∧
      y.2 ≤ MomentTail.charge N M p + (12*port n M p+1) := by
  obtain ⟨ht,hc⟩ := probe_eq (port n M p) s
  by_cases h : port n M p ≤ s.length
  · obtain ⟨hi,ho⟩ := max_le_iff.mp h
    have hz : (seed n M p s).2 = 3*seedBits n M p := MomentWire.sample_cost hi
    obtain ⟨he,hy,hu⟩ := writeTemplate_spec PrimeTable.framedTree o N hn M w hm hw (seed n M p s).1
    obtain ⟨hd,_,_,hv⟩ := flush_eq hy ho
    simp only [walk,ht,decide_eq_true h,ite_eq_left rfl,hc,min_eq_left h]
    constructor
    · intro _
      refine ⟨_,rfl,?_,?_,flush_stored hy (Keeps.refl 0 s) ho⟩
      · exact (congrArg (Cache.readInts (Role p) (Fin n)) hd).trans he
      · exact (congrArg Array.size hd).trans hy
    · rw [hv,hz]
      unfold MomentTail.charge port MomentWire.answerBits
      omega
  · simp only [walk,ht,decide_eq_true_eq,ite_eq_right h,hc]
    exact ⟨fun hh => (h hh).elim,by omega⟩

end DyadicRank.MomentChoice
