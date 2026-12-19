import MathProofs.ATSPCore.Decision

/-! A bounded circuit for the entire deletion witness, including all
failed attempts to discard a vertex. It need not recover any walk. The
construction is generic in the cleanliness predicate: any test that
rebuilds on an extended bank and a new mask bank drives the same greedy
shrink. The walk test is one instance. -/
namespace ATSPCore.Circuit
open Finset Emit

variable {X V : Type} [Fintype V] [Enum V] [DecidableEq V] {G : Bank X} {k : ℕ}
  {M : V → Wire X} {P : X → Finset V → Prop}

/-- A cleanliness test that rebuilds on any extended bank and any mask bank,
at a fixed gate cost. -/
abbrev CleanTest (G : Bank X) (k : ℕ) (P : X → Finset V → Prop) :=
  ∀ {D : Bank X} {M' : V → Wire X}, Into G D → Into (Bank.of M') D →
    Has D k (fun x => P x (members M' x))

/-- A test rebuilds on any extension of a larger bank. -/
def CleanTest.weaken {D : Bank X} (test : CleanTest G k P) (i : Into G D) : CleanTest D k P :=
  fun j h => test (i.trans j) h

def gPruneCost (n k : ℕ) := n*2 + k + n*3

def prune_gates (test : CleanTest G k P) (h : Into (Bank.of M) G) (v : V) :
    Makes G (gPruneCost (Fintype.card V) k)
      (Bank.of fun y x => y ∈ prune (P x) v (members M x)) :=
  let ok := fun x => P x ((members M x).erase v)
  let a : Has G (Fintype.card V*2 + k) ok :=
    ((erase_mask h v).thenBit (test Into.left Into.right)).convert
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

def shrink_gates : (l : List V) → {G : Bank X} → {M : V → Wire X} →
    CleanTest G k P → Into (Bank.of M) G →
    Makes G (l.length*gPruneCost (Fintype.card V) k)
      (Bank.of fun y x => y ∈ shrink (P x) l (members M x))
  | [], _, _, _, h =>
    (Makes.read ((Into.of fun _ _ => by simp [shrink]).trans h)).mono (Nat.zero_le _)
  | v::l, _, _, test, h =>
    ((prune_gates test h v).keep ((shrink_gates l (test.weaken Into.left) Into.right).recast
      fun _ _ => by simp only [members_of,shrink])).mono
      (by rw [List.length_cons,Nat.succ_mul,Nat.add_comm])

def gOracleCost (n k : ℕ) := n*gPruneCost n k + n*(k+1)

/-- The greedy deletion witness, deleting in the order of `Enum`. -/
def oracle_gates (test : CleanTest G k P) (h : Into (Bank.of M) G) :
    Makes G (gOracleCost (Fintype.card V) k)
      (Bank.of fun y x => y ∈ witnessOf (P x) (Enum.items V) (members M x)) :=
  let B : V → Wire X := fun y x =>
    y ∈ shrink (P x) (Enum.items V) (members M x)
  let g := (shrink_gates (Enum.items V) test h).mono (le_of_eq (by rw [Enum.count]))
  g.keep (make _ fun y =>
    (((test Into.left (h.trans Into.left)).bin
      (member (G := G ∪ Bank.of B) Into.right y) (fun p q => ¬p ∧ q)).convert fun x => by
      simp only [witnessOf]
      split
      next hp => simp [hp]
      next hp => simp [hp,B]))

/-! The walk instance. The cost definitions keep their dimensions; the test
rebuilds from the edge programs on any extended bank. -/

variable {H E : X → V → V → Prop}

/-- The walk cleanliness test rebuilds on any extended bank and mask. -/
def cleanTest (e : Edges G k H E) (L : ℕ) :
    CleanTest G (cleanCost (Fintype.card V) k L) (fun x => Clean (H x) (E x) L) :=
  fun i h => clean_gates (e.weaken i) h L

def pruneCost (n t L : ℕ) := gPruneCost n (cleanCost n t L)

def oracleCost (n t L : ℕ) := gOracleCost n (cleanCost n t L)

end ATSPCore.Circuit
