import MathProofs.HasseStarForest.ForestField

namespace HasseStarForest.ForestPieces
open MvPolynomial OrderedIntegral IntervalPrimeFilter PrimeSearch
noncomputable section
variable {K p : ℕ} [Fact p.Prime]

def atom (i : Fin (K+2)) : MvPolynomial (Fin K) ℤ :=
  if i.val = 0 then 0 else if h : i.val - 1 < K then X ⟨i.val-1,h⟩ else 1

def rationalTerm (t : Term K) : MvPolynomial (Fin K) ℚ :=
  C ((t.sign : ℚ) / t.divisors.prod) *
    MvPolynomial.map (Int.castRingHom ℚ) (t.factors.map atom).prod

def rationalPoly (a : Expr K) := ((expand a 0).map rationalTerm).sum

theorem factors_cast (l : List (Fin (K+2))) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (l.map atom).prod =
      (l.map (endpoint (p := p))).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, List.map_cons, List.prod_cons]
    unfold atom endpoint
    split
    · simp
    split <;> simp

theorem rational_coeff (a : Expr K) (ha : Closed a) (hp : size a < p) (d : Fin K →₀ ℕ) :
    Reduces p ((rationalPoly a).coeff d) ((fieldPoly a).coeff d) := by
  suffices ∀ l : List (Term K), (∀ t ∈ l, t ∈ expand a 0) →
      Reduces p ((l.map rationalTerm).sum.coeff d)
        ((l.map (fieldTerm (p := p))).sum.coeff d) from this _ (fun _ h => h)
  intro l
  induction l with
  | nil => simpa using (reducesInt (p := p) 0)
  | cons t l ih =>
    intro h
    rw [List.forall_mem_cons] at h
    simp only [List.map_cons, List.sum_cons]
    suffices Reduces p ((rationalTerm t).coeff d) ((fieldTerm (p := p) t).coeff d) from
      reducesAdd this (ih h.2)
    rw [rationalTerm, fieldTerm, coeff_C_mul, coeff_C_mul, ← factors_cast,
      coeff_map, coeff_map]
    exact reducesMul (closed_coeff a ha hp t h.1) (reducesInt _)

theorem rational_factors_degree (l : List (Fin (K+2))) :
    (MvPolynomial.map (Int.castRingHom ℚ) (l.map atom).prod).totalDegree ≤ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, List.length_cons]
    have h : (MvPolynomial.map (Int.castRingHom ℚ) (atom i)).totalDegree ≤ 1 := by
      unfold atom
      split
      · simp
      split <;> simp
    exact (totalDegree_mul _ _).trans (by omega)

theorem rational_degree (a : Expr K) : (rationalPoly a).totalDegree ≤ size a := by
  suffices ∀ l : List (Term K), (∀ t ∈ l, Good (size a) t) →
      (l.map (rationalTerm)).sum.totalDegree ≤ size a from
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
    unfold rationalTerm
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact (rational_factors_degree _).trans ((Nat.le_add_right _ _).trans h.1.1)

theorem rational_support (a : Expr K) {n : ℕ} (hn : K + size a ≤ n) :
    ∀ d ∈ (rationalPoly a).support, K + ∑ i, d i ≤ n := by
  intro d hd
  have h := (le_totalDegree hd).trans (rational_degree a)
  rw [Finsupp.sum_fintype _ _ (by simp)] at h
  exact (Nat.add_le_add_left h _).trans hn

theorem moment_tickets (a : Expr K) (ha : Closed a) {n : ℕ}
    (hn : K + size a ≤ n) (hp : n < p) :
    Reduces p (orderedMoment (rationalPoly a))
      (Nat.card (Ticket n (fieldPoly (p := p) a)) : ZMod p) := by
  have h := rational_coeff a ha (by omega : size a < p)
  rw [forest_tickets a hn hp, orderedMoment]
  have sub : (fieldPoly (p := p) a).support ⊆ (rationalPoly a).support := by
    intro d hd
    rw [mem_support_iff] at hd ⊢
    intro e
    have r := h d
    rw [e] at r
    exact hd (reducesUnique r (by simpa using (reducesInt (p := p) 0)))
  rw [Finset.sum_subset sub (by
    intro d _ hd
    rw [notMem_support_iff.mp hd, zero_mul])]
  apply reducesSum
  intro d hd
  apply reducesMul (h d)
  apply reducesProd
  intro t _
  let b := t.val + 1 + prefixSum d t
  have hb : b < p := lt_of_le_of_lt ((Nat.add_le_add t.isLt
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))).trans
      (rational_support a hn d hd)) hp
  have nz : (b : ZMod p) ≠ 0 := by
    intro he
    have eq := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hb, ZMod.val_zero] at eq
    unfold b at eq
    omega
  refine ⟨1, b, by simpa using nz, ?_, ?_⟩
  · simp [b]
  · simp [b]

def integral (a : Expr K) : ℝ :=
  iterIntegral K (fun x => MvPolynomial.eval x
    (MvPolynomial.map (algebraMap ℚ ℝ) (rationalPoly a))) 1

variable (n N : ℕ)
local notation "q" => (selected (n+N+1) (N+1))
local instance selectedPrime (i : Fin (N+1)) : Fact (q i).Prime :=
  ⟨(selected_spec (n+N+1) (N+1)).1 i⟩

/-- A single real identity suffices for all scanned primes, even when the
expressions differ across the finite family of anchor orders. -/
theorem recover_integrals {I : Type} [Fintype I] (a : I → Expr K)
    (ha : ∀ j, Closed (a j)) (hn : ∀ j, K + size (a j) ≤ n)
    (c : ℕ) (hc : c ≤ N.factorial)
    (vol : (c : ℝ) = N.factorial * ∑ j, integral (a j)) :
    c = PrimeSearch.lift (n+N+1) (N+1) (fun i =>
      N.factorial * ∑ j, Nat.card (Ticket n (fieldPoly (p := q i) (a j)))) := by
  simp only [integral, iterIntegral_eval_cast] at vol
  have rat : (c : ℚ) = N.factorial * ∑ j, orderedMoment (rationalPoly (a j)) := by
    exact_mod_cast vol
  apply IntervalGrouping.bounded_recovery _ _ _ hc
  intro i
  have hp : n < q i := lt_trans (by omega : n < n+N+1)
    ((selected_spec (n+N+1) (N+1)).2.2.1 i)
  have nat (v : ℕ) : Reduces (q i) (v : ℚ) (v : ZMod (q i)) := by
    simpa using (reducesInt (p := q i) (v : ℤ))
  have lhs := nat c
  rw [rat] at lhs
  have rhs := reducesMul (nat N.factorial)
    (reducesSum Finset.univ _ _ (fun j _ => moment_tickets (a j) (ha j) (hn j) hp))
  have e := reducesUnique lhs rhs
  rw [← Nat.cast_sum, ← Nat.cast_mul] at e
  simpa only [ZMod.val_natCast] using congrArg ZMod.val e

end
end HasseStarForest.ForestPieces
