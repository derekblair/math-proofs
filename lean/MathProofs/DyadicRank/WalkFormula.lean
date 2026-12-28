import MathProofs.DyadicRank.FormulaOrder
import MathProofs.DyadicRank.WalkCost

/-! The builder reads only the discovered jobs. Its two iteration orders
are the bucket list and the increasing list of remaining role indices. -/
namespace DyadicRank.Sieve.Pinned.Discovery
open Tape (Formula)
open Tape.Formula
open Route (Input)
variable {n p : ℕ} {I : Type}

def injectList (l : List (Fin n)) : (p : ℕ) → (Fin p → Fin n → Formula I) → Formula I
  | 0, _ => .lit 1
  | p+1, w =>
    let free := node true (collect (w 0) l) (injectList l p (fun j => w j.succ))
    let collisions := collect (fun i => injectList l p (combine w i)) (List.finRange p)
    node false free (node true collisions (.lit (-1)))

theorem injectList_spec (l : List (Fin n)) (s : Finset (Fin n))
    (hd : l.Nodup) (he : l.toFinset = s) (p : ℕ) (w : Fin p → Fin n → Formula I) :
    Reorders (injectList l p w) (inject s p w) := by
  induction p with
  | zero => exact Reorders.refl _
  | succ p ih =>
    rw [injectList,inject]
    exact Reorders.binary false
      (Reorders.binary true (reorders_gather l s hd he (w 0) (w 0)
        (fun _ => Reorders.refl _)) (ih (fun j => w j.succ)))
      (Reorders.binary true (reorders_gather (List.finRange p) Finset.univ
        (List.nodup_finRange p) (ids p) (fun i => injectList l p (combine w i))
        (fun i => inject s p (combine w i)) (fun i => ih (combine w i))) (Reorders.refl _))

abbrev Expr (n p : ℕ) := Formula (Role p × Fin n)

def build (p : ℕ) (j : Job n) : Expr n p :=
  node true (node true (.leaf (.inl false,j.1.1)) (.leaf (.inl true,j.1.2)))
    (injectList j.2 p (middleInputs n p))

def trees (p : ℕ) (js : List (Job n)) := js.map (build p)

variable {N : Input n} {js : List (Job n)}

theorem Covers.tree (h : Covers N p js) (j : Job n) (hj : j ∈ js) :
    Reorders (build p j) (pairFormula N p j.1) := by
  obtain ⟨hd,he⟩ := h.data j hj
  by_cases hp : p = 0
  · subst p
    exact Reorders.refl _
  · rw [ite_eq_right hp] at he
    exact Reorders.binary true (Reorders.refl _)
      (injectList_spec j.2 _ hd he p (middleInputs n p))

theorem Covers.fold (h : Covers N p js) {A : Type} [AddCommMonoid A]
    (f : Expr n p → A) (hf : ∀ a b, Reorders a b → f a = f b) :
    ((trees p js).map f).sum = ∑ t ∈ eligible N p, f (pairFormula N p t) := by
  rw [trees,List.map_map]
  exact h.sum _ _ (fun j hj => hf _ _ (h.tree j hj))

theorem Covers.each (h : Covers N p js) (P : Expr n p → Prop)
    (hf : ∀ a b, Reorders a b → (P a ↔ P b)) :
    (∀ a ∈ trees p js, P a) ↔ ∀ t ∈ eligible N p, P (pairFormula N p t) := by
  constructor
  · intro ha t ht
    rw [← h.support,List.mem_toFinset] at ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    exact (hf _ _ (h.tree j hj)).mp (ha _ (List.mem_map.mpr ⟨j,hj,rfl⟩))
  · intro ht a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    apply (hf _ _ (h.tree j hj)).mpr
    apply ht
    rw [← h.support,List.mem_toFinset]
    exact List.mem_map.mpr ⟨j,hj,rfl⟩

theorem Covers.value (h : Covers N p js) {R : Type} [CommRing R] (x : Role p × Fin n → R) :
    Tape.Formula.value x (collect id (trees p js)) = Tape.Formula.value x (circuit N p) := by
  rw [value_collect,circuit,value_gather]
  exact h.fold (Tape.Formula.value x) (fun _ _ e => e.eval x)

end DyadicRank.Sieve.Pinned.Discovery
