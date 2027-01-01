import MathProofs.HasseJump.BagSelectSweep

/-! # The root of a conditioned partition count

The order of the two sides matters. At a full guide the two contact
counts have to reach the separator size, and each trace set has to
describe one nonempty component. The final test sees two integers.
-/

namespace HasseJump.Frontier.Detour.Select.Colour
open Finset Guide Mass

variable {n k b : ℕ} {G : Graph n} {U C A : Area n} {p : Query n}
    {t : GuideTree n} {L : Finset (Area n)} {z : Triple n}

def accept (k : ℕ) (r : State n) : Bool :=
  r.good && decide (r.size.1 ≤ k) && decide (r.first.1 = r.size.1) &&
    decide (r.second.1 = r.size.1) && wholeBit r.xs && wholeBit r.ys

abbrev Test := ℕ → ℕ → Bool

def pass (G : Graph n) (U C : Area n) (k : ℕ) (p : Query n) (t : GuideTree n)
    (test : Test) : ℕ :=
  eval (sweep G U C p t) fun r =>
    if accept k r && test r.size.1 r.outside.1 then 1 else 0

def ready (G : Graph n) (U : Area n) (k : ℕ) (p : Query n) (z : Triple n) :=
  accept k (summary G univ ∅ U ∅ p z)

theorem accept_iff :
    accept k (summary G univ A U C p z) = true ↔
      Legal G univ U p z ∧ z.1.card ≤ k ∧ Touch G z.2.1 z.1 ∧ Touch G z.2.2 z.1 ∧
        Whole G z.2.1 ∧ Whole G z.2.2 := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq]
  simp only [summary,tally,inter_univ,decide_eq_true_eq,
    hits_iff,wholeBit_iff]
  tauto

theorem pass_eq (links : t.Linked) (all : t.names = univ) (cov : t.Covers G)
    (test : Test) :
    pass G U C k p t test = ∑ z ∈ cube univ,
      if ready G U k p z = true ∧ test z.1.card (z.1 \ C).card = true then 1 else 0 := by
  rw [pass,sweep_full links all cov _]
  refine sum_congr rfl fun x _ => ?_
  have same : accept k (summary G univ t.bag U C p x) = ready G U k p x := by
    apply Bool.eq_iff_iff.mpr
    rw [ready,accept_iff,accept_iff]
  simp only [same,Bool.and_eq_true]
  simp only [summary,tally,inter_univ]

theorem ready_near_iff (sym : ∀ x y, G x y = G y x) :
    ready G U k p z = true ∧ Near L b z.1 ↔
      z ∈ PrefixRank.fiber Index.bit (triples G L b k U) p := by
  rcases z with ⟨S,X,Y⟩
  rw [ready,accept_iff,PrefixRank.mem_fiber,mem_triples_iff sym]
  simp only [Legal,inter_univ,mem_univ,true_implies,PrefixRank.accepts,disjoint_left]
  tauto

end HasseJump.Frontier.Detour.Select.Colour
