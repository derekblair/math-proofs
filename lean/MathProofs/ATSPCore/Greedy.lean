import MathProofs.ATSPCore.Decision

/-! A bounded circuit for the entire deletion witness, including all
failed attempts to discard a vertex. It need not recover any walk. -/
namespace ATSPCore.Circuit
open Finset Emit

variable {X V : Type} [Fintype V] [Enum V] [DecidableEq V] {G : Bank X} {k : ℕ}
  {M : V → Wire X} {H E : X → V → V → Prop}

def pruneCost (n t L : ℕ) := n*2 + cleanCost n t L + n*3

def prune_gates (e : Edges G k H E) (h : Into (Bank.of M) G) (L : ℕ) (v : V) :
    Makes G (pruneCost (Fintype.card V) k L)
      (Bank.of fun y x => y ∈ prune (Clean (H x) (E x) L) v (members M x)) :=
  let ok := fun x => Clean (H x) (E x) L ((members M x).erase v)
  let a : Has G (Fintype.card V*2 + cleanCost (Fintype.card V) k L) ok :=
    ((erase_mask h v).thenBit (clean_gates (e.weaken Into.left) Into.right L)).convert
      fun x => by rw [members_erase]
  let guard : Has (G ∪ {ok}) 0 ok := Has.input ⟨.inr (),rfl⟩
  Makes.keep a (make _ fun y =>
    (((member h y).weaken (H := G ∪ {ok}) Into.left).bin
      ((Has.lit _ (y ≠ v)).bin guard Or) And).convert (by
      intro x
      simp only [prune,ok]
      split
      next c => simp [c]
      next c => simp [c,and_comm]))

def shrink_gates (L : ℕ) : (l : List V) → {G : Bank X} → {M : V → Wire X} →
    Edges G k H E → Into (Bank.of M) G →
    Makes G (l.length*pruneCost (Fintype.card V) k L)
      (Bank.of fun y x => y ∈ shrink (Clean (H x) (E x) L) l (members M x))
  | [], _, _, _, h =>
    (Makes.read ((Into.of fun _ _ => by simp [shrink]).trans h)).mono (Nat.zero_le _)
  | v::l, _, _, e, h =>
    ((prune_gates e h L v).keep ((shrink_gates L l (e.weaken Into.left) Into.right).recast
      fun _ _ => by simp only [members_of,shrink])).mono
      (by rw [List.length_cons,Nat.succ_mul,Nat.add_comm])

def oracleCost (n t L : ℕ) := n*pruneCost n t L + n*(cleanCost n t L+1)

/-- The greedy deletion witness, deleting in the order of `Enum`. -/
def oracle_gates (e : Edges G k H E) (h : Into (Bank.of M) G) (L : ℕ) :
    Makes G (oracleCost (Fintype.card V) k L)
      (Bank.of fun y x => y ∈ witnessIn (H x) (E x) L (Enum.items V) (members M x)) :=
  let B : V → Wire X := fun y x =>
    y ∈ shrink (Clean (H x) (E x) L) (Enum.items V) (members M x)
  let g := (shrink_gates L (Enum.items V) e h).mono (le_of_eq (by rw [Enum.count]))
  g.keep (make _ fun y =>
    (((clean_gates e h L).weaken (H := G ∪ Bank.of B) Into.left).bin
      (member (G := G ∪ Bank.of B) Into.right y) (fun p q => ¬p ∧ q)).convert fun x => by
      simp only [witnessIn]
      split
      next hp => simp [hp]
      next hp => simp [hp,B])

end ATSPCore.Circuit
