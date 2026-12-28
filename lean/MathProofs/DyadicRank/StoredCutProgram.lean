import MathProofs.DyadicRank.StoredCutPolynomial
import MathProofs.DyadicRank.StoredBatchRank

/-! A noncomputable selection of simple programs. The length bound
applies to emitted instructions. No search or synthesis time is
inferred from the existence of the individual formulas. -/
noncomputable section
namespace DyadicRank.StoredCut
open StoredJet (Site divisor Implements Family)
open WordSieve (bits bound)
open scoped Classical
variable {n p M q L : ℕ} {N : Fin n → List (Fin n)}

def lengthBound (o : Order (Fin n)) (N : Fin n → List (Fin n)) (M p : ℕ) :=
  (allowance o N (bits n M p) p+1)*multiplier p+2

def Suitable (o : Order (Fin n)) (N : Fin n → List (Fin n)) (M : ℕ)
    (q : Radix.PrimeTape.Entry) (a : Tape.Formula (Site n p)) :=
  @Implements n p q.val ⟨q.property⟩ o N 0 (StoredDag.program a) ∧
    Tape.Ram.SimpleFormula a ∧ (StoredDag.keys a).card+2 ≤ lengthBound o N M p

theorem exists_formula (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (M p : ℕ)
    (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^bits n M p)
    (hg : q.val.Coprime (divisor o N)) :
    ∃ a : Tape.Formula (Site n p), Suitable o N M q a := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  obtain ⟨a,s,hs,he,hk,hc⟩ := represent o N hn hq hg p
  rw [Finset.empty_union] at hk
  refine ⟨a,?_,hs,Nat.add_le_add_right ((Finset.card_le_card hk).trans hc) 2⟩
  intro v
  rw [StoredDag.program_eq,he,apply_poly,StoredJet.contract_eq q.val o N hn hg]

def select (o : Order (Fin n)) (N : Fin n → List (Fin n)) (M p : ℕ)
    (q : Radix.PrimeTape.Entry) : Tape.Formula (Site n p) :=
  if h : ∃ a : Tape.Formula (Site n p), Suitable o N M q a then Classical.choose h else .lit 0

def family (o : Order (Fin n)) (N : Fin n → List (Fin n)) (M p : ℕ) : Family n p :=
  fun q => StoredDag.program (select o N M p q)

theorem ready (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (hl : lengthBound o N M p ≤ L) :
    StoredBatch.Ready σ o N M 0 L (family o N M p) := by
  refine StoredBatch.of_formula σ o (a := select o N M p) ?_
  intro q hq
  have hex := exists_formula o hn M p q (StoredJet.screen_fit σ o N M p _ hq)
    ((StoredJet.screen_spec σ o N M p).2.2.2 _ hq)
  rw [select,dite_eq_left hex]
  obtain ⟨hi,hs,hc⟩ := Classical.choose_spec hex
  exact ⟨hi,hs,hc.trans hl⟩

end DyadicRank.StoredCut
