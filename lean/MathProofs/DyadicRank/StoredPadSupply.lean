import MathProofs.DyadicRank.StoredPadWitness
import MathProofs.DyadicRank.StoredPadOutput

/-! The short-program premise has a noncomputable witness at every
promised rank. Selecting that witness has no generation bound here. -/
noncomputable section
namespace DyadicRank.StoredPad
open Finset
open StoredJet (Program)
open StoredBuild (Independent)
open MomentLocal (quota quota_base)
open scoped Classical
variable {n p r q b : ℕ} {N : Route.Input n}

def allowance (n p b : ℕ) := StoredFast.factor (Route.height n) p b + 2

theorem free_exists [Fact q.Prime] (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) :
    ∃ P : Program n p, Independent N
      (quota n (Arena.entries N) r p * allowance n p b) q P := by
  obtain ⟨t,s,hs,he,hk,hc⟩ := free_can o hn hr hp ha hq ho
  rw [empty_union] at hk
  rw [Arena.depth_eq] at hc
  have hl : (StoredDag.keys t).card+2 ≤ quota n (Arena.entries N) r p * allowance n p b := by
    have hu := (Nat.succ_pos n).trans_le (quota_base n (Arena.entries N) hr hp).1
    rw [allowance,Nat.mul_add]
    exact Nat.add_le_add ((card_le_card hk).trans hc) (Nat.le_mul_of_pos_left _ hu)
  refine ⟨StoredDag.program t,?_,StoredDag.simple_compile _ hs,
    (StoredDag.compile_length t).trans_le hl,(Nat.le_succ ((StoredDag.keys t).card+1)).trans hl⟩
  intro v
  exact (StoredDag.program_eq t v).trans ((he v).trans (freePoly_eq N v))

def chosen (n p r b : ℕ) : Builder n p := fun _ N q =>
  if h : ∃ P : Program n p, Independent N
      (quota n (Arena.entries N) r p * allowance n p b) q.val P
  then Classical.choose h else empty n p

theorem supplies_chosen (n b : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    Supplies (chosen n p r b) r (allowance n p b) b := by
  intro o N hn ha q hq ho
  letI : Fact q.val.Prime := ⟨q.property⟩
  have he := free_exists o hn hr hp ha hq ho
  rw [chosen,dite_eq_left he]
  exact Classical.choose_spec he

end DyadicRank.StoredPad
