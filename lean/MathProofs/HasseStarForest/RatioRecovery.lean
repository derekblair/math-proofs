import MathProofs.HasseStarForest.ScanRecovery
import MathProofs.HasseStarForest.RatioGrid

namespace HasseStarForest.OrderedIntegral
open PrimeSearch Finset FiniteFieldQuadrature
noncomputable section

variable {K p : ℕ} [Fact p.Prime]

def value (n : ℕ) (f : MvPolynomial (Fin K) (ZMod p)) (x : Fin K → ℕ) :=
  (∏ i, weight p n (x i)) * ((∏ t, (x t : ZMod p)^t.val) *
    MvPolynomial.eval (ratios (fun i => (x i : ZMod p))) f)

abbrev Point (K n : ℕ) := ↥(Fintype.piFinset (fun _ : Fin K => range n))
abbrev Ticket (n : ℕ) (f : MvPolynomial (Fin K) (ZMod p)) :=
  Σ x : Point K n, Fin (value n f x.val).val

theorem ticket_count {n : ℕ} (hp : n < p) (f : MvPolynomial (Fin K) (ZMod p))
    (hf : ∀ a ∈ f.support, K + ∑ i, a i ≤ n) :
    (Nat.card (Ticket n f) : ZMod p) = ∑ a ∈ f.support, f.coeff a * monoDen a := by
  rw [ratio_grid hp f hf, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  trans ∑ x : Point K n, value n f x.val
  · apply sum_congr rfl
    intro x _
    rw [Fintype.card_fin, ZMod.natCast_zmod_val]
  · simpa only [value, Finset.attach_eq_univ] using
      (Finset.sum_attach (Fintype.piFinset (fun _ : Fin K => range n)) (value n f))

def code {n : ℕ} {f : MvPolynomial (Fin K) (ZMod p)} (w : Ticket n f) :
    Option (Fin K) → Fin (n+p)
  | none => ⟨w.2.val, w.2.isLt.trans_le ((ZMod.val_lt _).le.trans (Nat.le_add_left _ _))⟩
  | some i => ⟨w.1.val i, (mem_range.mp (Fintype.mem_piFinset.mp w.1.property i)).trans_le
      (Nat.le_add_right _ _)⟩

def bits {n : ℕ} {f : MvPolynomial (Fin K) (ZMod p)} (w : Ticket n f) :=
  univ.image fun i => (i, code w i)

theorem bits_card {n : ℕ} {f : MvPolynomial (Fin K) (ZMod p)} (w : Ticket n f) :
    (bits w).card = K+1 := by
  unfold bits
  rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e), card_univ,
    Fintype.card_option, Fintype.card_fin]

theorem bits_inj (n : ℕ) (f : MvPolynomial (Fin K) (ZMod p)) :
    Function.Injective (bits (n := n) (f := f)) := by
  intro u v huv
  have eq (i : Option (Fin K)) : (code u i).val = (code v i).val := by
    have h : (i, code u i) ∈ bits v := huv ▸ (show (i, code u i) ∈ bits u from
      mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    obtain ⟨j, _, hj⟩ := mem_image.mp h
    have eji : j = i := congrArg Prod.fst hj
    subst j
    exact congrArg (fun z => z.2.val) hj.symm
  rcases u with ⟨x, a⟩
  rcases v with ⟨y, b⟩
  have ex : x = y := Subtype.ext (funext fun i => eq (some i))
  subst y
  have ea : a = b := Fin.ext (eq none)
  subst b
  rfl

variable (n N : ℕ)
local notation "q" => (selected (n+N+1) (N+1))

local instance prime (i : Fin (N+1)) : Fact (q i).Prime :=
  ⟨(selected_spec (n+N+1) (N+1)).1 i⟩

/-- Conditional on a field representation at the selected primes. -/
theorem recover_tickets (c : ℕ) (hc : c ≤ N.factorial)
    (f : ∀ i, MvPolynomial (Fin K) (ZMod (q i)))
    (hf : ∀ i, ∀ a ∈ (f i).support, K + ∑ j, a j ≤ n)
    (h : ∀ i, (c : ZMod (q i)) = (N.factorial : ZMod (q i)) *
      ∑ a ∈ (f i).support, (f i).coeff a * monoDen a) :
    c = PrimeSearch.lift (n+N+1) (N+1)
      (fun i => N.factorial * Nat.card (Ticket n (f i))) := by
  apply IntervalGrouping.bounded_recovery _ _ _ hc
  intro i
  have hp : n < q i := lt_trans (by omega : n < n+N+1)
    ((selected_spec (n+N+1) (N+1)).2.2.1 i)
  have he := h i
  rw [← ticket_count hp _ (hf i), ← Nat.cast_mul] at he
  simpa only [ZMod.val_natCast] using congrArg ZMod.val he

end
end HasseStarForest.OrderedIntegral
