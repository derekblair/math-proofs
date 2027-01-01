import MathProofs.DyadicRank.StoredSynthPoints

/-! Share one reference table across the search. Testing the
unscaled partials also tests directions at zero coordinates. -/
namespace DyadicRank.StoredSynth
open StoredJet (Program Site)
open StoredFast (Literal)
variable {n p q : ℕ}

abbrev Point (n p q : ℕ) := Site n p → ZMod q
abbrev Table (n p q : ℕ) := List (Point n p q × (ZMod q × Point n p q))

def samples (T : Program n p) (q : ℕ) : Table n p q :=
  (assignments q (sites n p)).map fun x => (x,sample T x)

def table (N : Fin n → List (Fin n)) (p q : ℕ) := samples (baseline N p) q

def accepts (t : Table n p q) (P : Program n p) : Bool :=
  t.all fun row =>
    let y := sample P row.1
    decide (y.1 = row.2.1 ∧ ∀ i, y.2 i = row.2.2 i)

theorem table_length (N : Fin n → List (Fin n)) (p q : ℕ) :
    (table N p q).length = q^((2+p)*n) := by
  simp only [table,samples,List.length_map,assignments_length,sites_length]

theorem accepts_iff [NeZero q] (N : Fin n → List (Fin n)) (P : Program n p) :
    accepts (table N p q) P = true ↔ Literal q N P := by
  have ht : accepts (table N p q) P = true ↔
      ∀ x : Point n p q, sample P x = sample (baseline N p) x := by
    simp only [accepts,table,samples,List.all_eq_true,List.forall_mem_map,decide_eq_true_eq]
    constructor
    · intro h x
      obtain ⟨a,b⟩ := h x (mem_points x)
      exact Prod.ext a (funext b)
    · intro h x _
      rw [h x]
      exact ⟨rfl,fun _ => rfl⟩
  rw [ht,same]
  simp only [baseline_eq]
  rfl

end DyadicRank.StoredSynth
