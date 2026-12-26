import MathProofs.HasseStarForest.FactorResidues
import MathProofs.HasseStarForest.BoundedChain

namespace HasseStarForest.ChainFactors
open IntervalFactorClique
open scoped Classical
noncomputable section

abbrev Var (S : Type) (m : ℕ) := S ⊕ Fin (m + 1)
abbrev Factor (S : Type) (m : ℕ) := Var S m ⊕ Fin m
abbrev Dom (S : Type) (m n : ℕ) (_ : Var S m) := Fin (n + 1)

variable {S : Type} {m n p : ℕ} (read : Fin m → S)

def scope : Factor S m → Finset (Var S m)
  | .inl v => {v}
  | .inr i => {.inr i.castSucc, .inl (read i), .inr i.succ}

theorem covers (v : Var S m) : ∃ f, v ∈ scope read f := ⟨.inl v, by simp [scope]⟩

theorem arity (f : Factor S m) : (scope read f).card ≤ 3 := by
  cases f with
  | inl => simp [scope]
  | inr i =>
    unfold scope
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))

variable [NeZero p] (cost : ℕ → ℕ → ℕ)
  (w : Var S m → Fin (n + 1) → ZMod p)

/-- Initialization is folded into the unary weight of the first register. -/
def weight : (f : Factor S m) → Local (Dom S m n) (scope read) f → ZMod p
  | .inl v, l =>
    let a := l ⟨v, by simp [scope]⟩
    if v = .inr 0 → a.val = 0 then w v a else 0
  | .inr i, l =>
    let a := l ⟨.inr i.castSucc, by simp [scope]⟩
    let b := l ⟨.inl (read i), by simp [scope]⟩
    let c := l ⟨.inr i.succ, by simp [scope]⟩
    if c.val = a.val + cost i.val b.val then 1 else 0

variable [Fintype S]

theorem size :
    Nat.card (Vertices (Dom S m n) (scope read) (weight read cost w)) ≤
      (Fintype.card S + (m + 1) + m) * ((n + 1)^3 * (p - 1)) := by
  simpa [Factor, Var] using vertex_bound (Dom S m n) (scope read) (weight read cost w)
    (n := n) (fun _ => by simp [Dom]) (arity read)

def input (x : S → Fin (n+1)) (i : ℕ) : ℕ :=
  if h : i < m then (x (read ⟨i,h⟩)).val else 0

omit [NeZero p] in
theorem product (x : S → Fin (n+1)) (q : Fin (m+1) → Fin (n+1)) :
    (∏ f, weight read cost w f (restrict (Dom S m n) (scope read) (Sum.elim x q) f)) =
      if BoundedChain.Tests 0 cost (input read x) q then
        ∏ v, w v (Sum.elim x q v) else 0 := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  have test (i : Fin m) : input read x i.val = (x (read i)).val := by simp [input]
  simp only [weight, restrict, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, false_implies,
    ite_true, Sum.inr.injEq, BoundedChain.Tests, test]
  split
  next h =>
    have hz (i : Fin (m+1)) : i = 0 → q i = 0 := by rintro rfl; exact Fin.ext h.1
    simp [h.2, Fintype.prod_sum_type]
    congr 1
    exact Finset.prod_congr rfl fun i _ => ite_eq_left (hz i)
  next h =>
    by_cases hz : (q 0).val = 0
    · obtain ⟨i, hi⟩ := not_forall.mp (fun ht => h ⟨hz, ht⟩)
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi))
    · apply mul_eq_zero_of_left
      apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (ite_eq_right (fun he => hz (he rfl)))

/-- After reducing the copied-choice count, only the original slot sum remains. -/
theorem evaluate (q : (S → Fin (n+1)) → Fin (m+1) → Fin (n+1))
    (ok : ∀ x, BoundedChain.Tests 0 cost (input read x) (q x)) :
    (Nat.card (ColoredClique (Dom S m n) (scope read)
      (copies _ _ (weight read cost w))) : ZMod p) =
      ∑ x, ∏ v, w v (Sum.elim x (q x) v) := by
  rw [residue_count _ _ _ (covers read)]
  let e := (Equiv.sumArrowEquivProdArrow S (Fin (m+1)) (Fin (n+1))).symm
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ y : Fin (m+1) → Fin (n+1), ∏ f, weight read cost w f
    (restrict (Dom S m n) (scope read) (Sum.elim x y) f)) = _
  simp_rw [product read cost w]
  rw [Finset.sum_eq_single (q x), ite_eq_left (ok x)]
  · intro y _ ne
    apply ite_eq_right
    intro hy
    apply ne
    exact funext fun j => Fin.ext (((BoundedChain.spec _ _ _ _).mp hy j).trans
      ((BoundedChain.spec _ _ _ _).mp (ok x) j).symm)
  · simp

end
end HasseStarForest.ChainFactors
