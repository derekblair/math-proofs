import MathProofs.DyadicRank.StoredSynthSearch

/-! Bound the search using a plain integer expression in n and p.
A shorter competing program can be used even without proving
that the integer bound dominates its length. -/
namespace DyadicRank.StoredSynth
open StoredJet (Program)
open Sieve.Pinned (circuit value_circuit circuit_size volume_le)
variable {n p q : ℕ} {P : Program n p}

def ceiling (n p : ℕ) := 1+n*n*(n+1)*Sieve.Pinned.coefficient p

def fromTarget (T : Program n p) (q : ℕ) : Program n p × ℕ :=
  let y := search (samples T q) (ceiling n p)
  (y.1.getD ⟨0,[]⟩,y.2)

def generate (N : Fin n → List (Fin n)) (p q : ℕ) := fromTarget (baseline N p) q

theorem witness [NeZero q] (N : Fin n → List (Fin n)) (p : ℕ) :
    ∃ P : Program n p, Valid (table N p q) P ∧ P.k ≤ ceiling n p := by
  let f := circuit N p
  refine ⟨StoredDag.program f,⟨(accepts_iff _ _).mpr ?_,StoredDag.simple_sites N p,
    StoredDag.compile_length f⟩,?_⟩
  · intro v
    rw [StoredDag.program_eq,StoredCut.apply_poly,value_circuit]
  · exact (StoredDag.keys_le f).trans ((circuit_size N p).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (volume_le N p)) _))

theorem won (t : Table n p q) (k : ℕ)
    (h : ∃ P : Program n p, Valid t P ∧ P.k ≤ k) :
    ∃ P, (search t k).1 = some P ∧ Valid t P ∧ P.k ≤ k := by
  obtain ⟨W,hw,hle⟩ := h
  cases e : (search t W.k).1 with
  | none => exact False.elim (search_hit t hw e)
  | some P =>
    have he : (search t k).1 = some P := by rw [stable t e hle,e]
    exact ⟨P,he,search_some _ _ he⟩

theorem least (t : Table n p q) (k : ℕ) (h : (search t k).1 = some P)
    (W : Program n p) (hw : Valid t W) :
    P.k ≤ W.k ∧ (search t k).2 ≤ trials ((2+p)*n) W.k := by
  rcases le_total k W.k with hk|hk
  · have he := stable t h hk
    have hp := search_some t W.k (show (search t W.k).1 = some P by rw [he,h])
    exact ⟨hp.2,(congrArg Prod.snd he.symm).le.trans (search_bound t W.k)⟩
  · cases e : (search t W.k).1 with
    | none => exact False.elim (search_hit t hw e)
    | some V =>
      have he := stable t e hk
      rw [he] at h ⊢
      exact ⟨(search_some _ _ h).2,search_bound t W.k⟩

end DyadicRank.StoredSynth
