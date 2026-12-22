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

/-- No free position remains in a product of rooted trees. -/
def Closed : Expr K → Prop
  | .one | .root _ _ => True
  | .vertex _ _ _ => False
  | .join a b => Closed a ∧ Closed b

theorem closed_power (a : Expr K) (ha : Closed a) (h) :
    ∀ t ∈ expand a h, t.power = 0 := by
  induction a with
  | one => simp [expand]
  | vertex => exact False.elim ha
  | join a b ia ib =>
    intro t ht
    rw [expand] at ht
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp ht
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hy
    simp [mul, ia ha.1 x hx, ib ha.2 y hy']
  | root ok a =>
    intro t ht
    rw [expand, integrate] at ht
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
    split at hi
    · simp only [limits, List.mem_append, List.mem_map] at hi
      rcases hi with ⟨x,_,rfl⟩ | ⟨x,_,rfl⟩ <;> rfl
    · contradiction

theorem closed_coeff (a : Expr K) (ha : Closed a) (hp : size a < p)
    (t : Term K) (ht : t ∈ expand a 0) :
    IntervalPrimeFilter.Reduces p ((t.sign : ℚ) / t.divisors.prod)
      ((t.sign : ZMod p) / t.divisors.prod * 0 ^ t.power) := by
  rw [closed_power a ha 0 t ht, pow_zero, mul_one]
  exact coefficient a hp 0 t ht

end
end HasseStarForest.ForestPieces
