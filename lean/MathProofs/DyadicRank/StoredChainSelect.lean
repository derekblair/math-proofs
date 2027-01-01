import MathProofs.DyadicRank.StoredChainSize
import MathProofs.DyadicRank.StoredChainGuard
import MathProofs.DyadicRank.StoredCoverSearch

/-! Test the chain law before either grouping. Failure costs a
census and a bounded inspection but emits no chain program. -/
namespace DyadicRank.StoredChain
open Route (Input)
open StoredJet (Program)
variable {n p U : ℕ} {N : Input n}

def select (N : Input n) (p U : ℕ) : Option (Program n p) :=
  if test N then some (generate N p) else StoredCover.select N p U

def admitted (N : Input n) (U : ℕ) : Prop := Law N ∨ StoredCover.load N ≤ U

def commonRate (p : ℕ) := max (rate p) (StoredCover.rate p)

theorem ready (hn : ∀ x, x ∉ N x) (hp : 0 < p) (hu : n+1 ≤ U) (he : Arena.entries N ≤ U)
    (ha : admitted N U) :
    ∃ P, select N p U = some P ∧ (∀ q, StoredFast.Literal q N P) ∧
      Tape.Ram.SimpleCode P.code ∧ P.code.length ≤ U*commonRate p ∧ P.k+1 ≤ U*commonRate p := by
  by_cases h : test N = true
  · obtain ⟨hs,hk,hl⟩ := generate_spec N p
    have ht := (hl.trans (fit N p hu he)).trans
      (Nat.mul_le_mul_left U (le_max_left _ (StoredCover.rate p)))
    rw [select,ite_eq_left h]
    exact ⟨_,rfl,fun _ v => generate_eq ((test_iff N).mp h) hp v,hs,ht,hk.trans ht⟩
  · have hc : StoredCover.capacity N ≤ U :=
      max_le (max_le hu he) (Or.resolve_left ha (fun e => h ((test_iff N).mpr e)))
    obtain ⟨P,ht,hv,hs,hl,hk⟩ := StoredCover.ready hn hp hc
    have hr := Nat.mul_le_mul_left U (le_max_right (rate p) (StoredCover.rate p))
    rw [select,ite_eq_right h]
    exact ⟨P,ht,hv,hs,hl.trans hr,hk.trans hr⟩

theorem miss (ha : ¬admitted N U) (p : ℕ) : select N p U = none := by
  obtain ⟨hl,hc⟩ := not_or.mp ha
  have ht : test N ≠ true := fun e => hl ((test_iff N).mp e)
  rw [select,ite_eq_right ht,StoredCover.miss (lt_of_not_ge hc)]

end DyadicRank.StoredChain
