import MathProofs.HasseStarForest.ForestPieces
import MathProofs.HasseStarForest.RatioRecovery

namespace HasseStarForest.ForestPieces
open MvPolynomial OrderedIntegral
noncomputable section
variable {K p : ℕ} [Fact p.Prime]

local notation "Poly" => MvPolynomial (Fin K) (ZMod p)

def endpoint (i : Fin (K+2)) : Poly :=
  if i.val = 0 then 0 else if h : i.val - 1 < K then X ⟨i.val-1,h⟩ else 1

theorem endpoint_degree (i : Fin (K+2)) :
    (endpoint (p := p) i).totalDegree ≤ 1 := by
  unfold endpoint
  split
  · simp
  split <;> simp

theorem factors_degree (l : List (Fin (K+2))) :
    (l.map (endpoint (p := p))).prod.totalDegree ≤ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    exact (totalDegree_mul _ _).trans (by have := endpoint_degree (p := p) i; omega)

/-- Specialize the free position to zero. Root primitives use only fixed endpoints. -/
def fieldTerm (t : Term K) : Poly :=
  C ((t.sign : ZMod p) / t.divisors.prod * 0 ^ t.power) *
    (t.factors.map endpoint).prod

def fieldPoly (a : Expr K) : Poly := ((expand a 0).map fieldTerm).sum

theorem field_degree (a : Expr K) : (fieldPoly (p := p) a).totalDegree ≤ size a := by
  suffices ∀ l : List (Term K), (∀ t ∈ l, Good (size a) t) →
      (l.map (fieldTerm (p := p))).sum.totalDegree ≤ size a from
    this _ (expand_good a 0)
  intro l
  induction l with
  | nil => simp
  | cons t l ih =>
    intro h
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, List.sum_cons]
    apply (totalDegree_add _ _).trans
    refine max_le ?_ (ih h.2)
    unfold fieldTerm
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact (factors_degree _).trans ((Nat.le_add_right _ _).trans h.1.1)

theorem field_support (a : Expr K) {n : ℕ} (hn : K + size a ≤ n) :
    ∀ d ∈ (fieldPoly (p := p) a).support, K + ∑ i, d i ≤ n := by
  intro d hd
  have h := (le_totalDegree hd).trans (field_degree a)
  rw [Finsupp.sum_fintype _ _ (by simp)] at h
  exact (Nat.add_le_add_left h _).trans hn

theorem forest_tickets (a : Expr K) {n : ℕ} (hn : K + size a ≤ n) (hp : n < p) :
    (Nat.card (Ticket n (fieldPoly (p := p) a)) : ZMod p) =
      ∑ d ∈ (fieldPoly (p := p) a).support, (fieldPoly a).coeff d * monoDen d :=
  ticket_count hp _ (field_support a hn)

end
end HasseStarForest.ForestPieces
