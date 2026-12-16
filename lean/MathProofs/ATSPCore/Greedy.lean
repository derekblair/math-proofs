import MathProofs.ATSPCore.Decision

/-! A bounded circuit for the entire deletion witness, including all
failed attempts to discard a vertex. It need not recover any walk. -/
namespace ATSPCore.Circuit
open Finset
open scoped Classical

variable {X V : Type} [Fintype V] {G : Bank X} {k : ℕ} {S : X → Finset V}
  {H E : X → V → V → Prop}

def pruneCost (n t L : ℕ) := n*2 + cleanCost n t L + n*3

lemma prune_gates (e : Edges G k H E) (h : mask S ⊆ G) (L : ℕ) (v : V) :
    Makes G (pruneCost (Fintype.card V) k L)
      (mask fun x => prune (Clean (H x) (E x) L) v (S x)) := by
  let U := fun x => (S x).erase v
  let ok := fun x => Clean (H x) (E x) L (U x)
  have a : Has G (Fintype.card V*2 + cleanCost (Fintype.card V) k L) ok :=
    (erase_mask h v).thenBit (clean_gates (e.weaken Set.subset_union_left) (selfMask G U) L)
  apply Makes.keep a
  apply make
  intro y
  have guard : Has (G ∪ {ok}) 0 ok := Has.input (.inr rfl)
  have bit := ((member h y).weaken (H := G ∪ {ok}) Set.subset_union_left).bin
    ((Has.lit _ (y ≠ v)).bin guard Or) And
  exact bit.convert (by
    intro x
    simp only [prune,ok,U]
    split
    · tauto
    rw [mem_erase]
    tauto)

theorem shrink_gates (e : Edges G k H E) (h : mask S ⊆ G) (L : ℕ) (l : List V) :
    Makes G (l.length*pruneCost (Fintype.card V) k L)
      (mask fun x => shrink (Clean (H x) (E x) L) l (S x)) := by
  induction l generalizing G S with
  | nil => rw [List.length_nil,zero_mul]; exact mask_free h
  | cons v l ih =>
    rw [List.length_cons,Nat.succ_mul,add_comm]
    exact (prune_gates e h L v).keep (ih (e.weaken Set.subset_union_left) (selfMask G _))

def oracleCost (n t L : ℕ) := n*pruneCost n t L + n*(cleanCost n t L+1)

theorem oracle_gates (e : Edges G k H E) (h : mask S ⊆ G) (L : ℕ) :
    Makes G (oracleCost (Fintype.card V) k L)
      (mask fun x => witness (H x) (E x) L (S x)) := by
  let B := fun x => shrink (Clean (H x) (E x) L) univ.toList (S x)
  have g := shrink_gates e h L univ.toList
  rw [length_toList,card_univ] at g
  apply g.keep
  apply make
  intro y
  have bit := ((clean_gates e h L).weaken (H := G ∪ mask B) Set.subset_union_left).bin
    (member (selfMask G B) y) (fun p q => ¬p ∧ q)
  apply bit.convert
  intro x
  simp only [witness,witnessIn]
  split
  next hp => simp [hp]
  next hp => simp [hp,B]

end ATSPCore.Circuit
