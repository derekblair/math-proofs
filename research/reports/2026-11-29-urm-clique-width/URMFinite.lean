import URMSentence

namespace URMPortEncoding.Monadic
open URMCliquePorts
variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : V → V → Prop) [DecidableRel G] (p : V → V)

/-- Exhaustive semantics, with each set quantifier ranging over the power set. -/
def test : {n k : ℕ} → Formula n k → (Fin n → V) → (Fin k → Finset V) → Bool
  | _, _, .eq x y, v, _ => decide (v x = v y)
  | _, _, .mate x y, v, _ => decide (v y = p (v x))
  | _, _, .edge x y, v, _ => decide (G (v x) (v y))
  | _, _, .mem x s, v, w => decide (v x ∈ w s)
  | _, _, .partnerMem x s, v, w => decide (p (v x) ∈ w s)
  | _, _, .neg a, v, w => !test a v w
  | _, _, .conj a b, v, w => test a v w && test b v w
  | _, _, .imp a b, v, w => decide (test a v w = true → test b v w = true)
  | _, _, .every a, v, w => decide (∀ x, test a (cons x v) w = true)
  | _, _, .someV a, v, w => decide (∃ x, test a (cons x v) w = true)
  | _, _, .everySet a, v, w => decide (∀ s, test a v (cons s w) = true)
  | _, _, .someSet a, v, w => decide (∃ s, test a v (cons s w) = true)

def sets {k : ℕ} (w : Fin k → Finset V) (i : Fin k) : Set V := ↑(w i)

omit [Fintype V] [DecidableEq V] in
private theorem sets_cons {k : ℕ} (w : Fin k → Finset V) (s : Finset V) :
    sets (cons s w) = cons (↑s : Set V) (sets w) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem test_spec {n k : ℕ} (a : Formula n k) (v : Fin n → V) (w : Fin k → Finset V) :
    test G p a v w = true ↔ holds G p a v (sets w) := by
  induction a with
  | eq | mate | edge | mem | partnerMem => simp [test,holds,sets]
  | neg a ih => simp only [test,holds,Bool.not_eq_true',← ih,Bool.not_eq_true]
  | conj a b ia ib => simp only [test,holds,Bool.and_eq_true,ia,ib]
  | imp a b ia ib => simp only [test,holds,decide_eq_true_eq,ia,ib]
  | every a ih | someV a ih => simp only [test,holds,decide_eq_true_eq,ih]
  | everySet a ih =>
    classical
    simp only [test,holds,decide_eq_true_eq,ih,sets_cons]
    constructor
    · intro h s
      simpa using h s.toFinset
    · exact fun h s => h ↑s
  | someSet a ih =>
    classical
    simp only [test,holds,decide_eq_true_eq,ih,sets_cons]
    constructor
    · rintro ⟨s,h⟩
      exact ⟨↑s,h⟩
    · rintro ⟨s,h⟩
      exact ⟨s.toFinset,by simpa using h⟩

theorem test_bridges :
    test G p sentence Fin.elim0 Fin.elim0 = true ↔ Bridges G p := by
  rw [test_spec, show sets (V := V) (k := 0) Fin.elim0 = Fin.elim0 by
    funext i; exact Fin.elim0 i]
  exact meaning G p

end URMPortEncoding.Monadic
