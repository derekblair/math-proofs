import MathProofs.DyadicRank.CollisionFormula
import MathProofs.DyadicRank.PinnedRoles

/-! A host-only schedule for all labeled injections. Remove equal
endpoints and pairs supporting fewer than p distinct middle images.
Duplicate list entries do not duplicate any term. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Finset Tape.Formula
open Tape (Formula)
open scoped Classical
variable {n p : ℕ} {R : Type} [CommRing R]

def allowed (N : Fin n → List (Fin n)) (x y : Fin n) :=
  univ.filter fun a => a ≠ x ∧ a ≠ y ∧ a ∈ N x ∧ y ∈ N a

theorem mem_allowed (N : Fin n → List (Fin n)) (x y a : Fin n) :
    a ∈ allowed N x y ↔ a ≠ x ∧ a ≠ y ∧ a ∈ N x ∧ y ∈ N a := by
  simp only [allowed,mem_filter,mem_univ,true_and]

def eligible (N : Fin n → List (Fin n)) (p : ℕ) :=
  univ.filter fun t : Fin n × Fin n => t.1 ≠ t.2 ∧ p ≤ (allowed N t.1 t.2).card

def middleInputs (n p : ℕ) (i : Fin p) (a : Fin n) : Formula (Role p × Fin n) :=
  .leaf (.inr i,a)

def pairFormula (N : Fin n → List (Fin n)) (p : ℕ) (t : Fin n × Fin n) :
    Formula (Role p × Fin n) :=
  node true (node true (.leaf (.inl false,t.1)) (.leaf (.inl true,t.2)))
    (inject (allowed N t.1 t.2) p (middleInputs n p))

def circuit (N : Fin n → List (Fin n)) (p : ℕ) :=
  gather (eligible N p) (pairFormula N p)

/-- One literal term over the coefficient ring, also used over dual numbers. -/
def term (N : Fin n → List (Fin n)) (v : Role p × Fin n → R)
    (x y : Fin n) (f : Fin p → Fin n) :=
  if x ≠ y then
    if Function.Injective f ∧ ∀ i, f i ∈ allowed N x y then
      v (.inl false,x) * v (.inl true,y) * ∏ i, v (.inr i,f i)
    else 0
  else 0

theorem enough_images {s : Finset (Fin n)} {f : Fin p → Fin n}
    (hf : Function.Injective f) (hs : ∀ i, f i ∈ s) : p ≤ s.card := by
  have h : univ.image f ⊆ s := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hs i
  simpa only [card_image_of_injective _ hf,card_univ,Fintype.card_fin] using card_le_card h

private theorem value_pair (N : Fin n → List (Fin n)) (v : Role p × Fin n → R)
    (x y : Fin n) :
    (if x ≠ y ∧ p ≤ (allowed N x y).card then value v (pairFormula N p (x,y)) else 0) =
      ∑ f : Fin p → Fin n, term N v x y f := by
  split
  · rename_i h
    change v (.inl false,x) * v (.inl true,y) *
      value v (inject (allowed N x y) p (middleInputs n p)) = _
    rw [value_inject,injSum,mul_sum]
    refine sum_congr rfl fun f _ => ?_
    by_cases hf : Function.Injective f
    · by_cases hs : ∀ i, f i ∈ allowed N x y
      · simp [term,h.1,hf,masked,middleInputs,value,hs]
      · have hz : (∏ i, masked v (allowed N x y) (middleInputs n p i) (f i)) = 0 := by
          obtain ⟨i,hi⟩ := not_forall.mp hs
          exact prod_eq_zero (mem_univ i) (by simp [masked,hi])
        simp only [term,ite_eq_left h.1,hf,true_and,ite_true,ite_eq_right hs,hz,mul_zero]
    · simp [term,h.1,hf]
  · rename_i h
    symm
    refine sum_eq_zero fun f _ => ?_
    unfold term
    split
    · rename_i hxy
      exact ite_eq_right fun hf => h ⟨hxy,enough_images hf.1 hf.2⟩
    · rfl

theorem value_circuit (N : Fin n → List (Fin n)) (v : Role p × Fin n → R) :
    value v (circuit N p) =
      ∑ x, ∑ y, ∑ f : Fin p → Fin n, term N v x y f := by
  rw [circuit,value_gather,eligible,sum_filter,Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => value_pair N v x y

end DyadicRank.Sieve.Pinned
