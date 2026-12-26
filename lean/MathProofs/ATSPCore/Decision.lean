import MathProofs.ATSPCore.Gates
import MathProofs.ATSPCore.Shrink

/-! Unroll the walk test, sharing the complete preceding layer of
n bits before starting any output of the next layer. A mask enters as
one wire per label, so no construction takes a set-valued argument. -/
namespace ATSPCore.Circuit
open Finset Emit

variable {X V : Type} {G D K : Bank X} {k l : ℕ} {M : V → Wire X}
  {H E : X → V → V → Prop}

/-- The bank of membership wires of a family of sets, inlined before compilation. -/
@[reducible, macro_inline] def mask (S : X → Finset V) : Bank X := Bank.of fun v => fun x => v ∈ S x

/-- The labels whose wires hold at `x`. -/
noncomputable def members [Fintype V] (M : V → Wire X) (x : X) : Finset V :=
  open scoped Classical in univ.filter fun v => M v x

@[simp] lemma mem_members [Fintype V] {x : X} {v : V} : v ∈ members M x ↔ M v x := by
  simp [members]

lemma members_of [Fintype V] (S : X → Finset V) (x : X) :
    members (fun v x => v ∈ S x) x = S x := by
  ext
  simp

def member (h : Into (Bank.of M) G) (v : V) : Has G 0 (M v) := Has.input (h ⟨v,rfl⟩)

def Makes.keep (h : Makes G k D) (u : Makes (G ∪ D) l K) : Makes G (k+l) K := h.both.trans u

structure Edges (G : Bank X) (t : ℕ) (H E : X → V → V → Prop) where
  pair : ∀ u v, Has G t (fun x => H x u v)
  arc : ∀ u v, Has G t (fun x => E x u v)

def Edges.weaken (e : Edges G k H E) (i : Into G D) : Edges D k H E :=
  ⟨fun u v => (e.pair u v).weaken i,fun u v => (e.arc u v).weaken i⟩

def walkLayer (n t : ℕ) := n*(n*(t+2)+2)

lemma members_erase [Fintype V] [DecidableEq V] (v : V) (x : X) :
    members (fun u x => u ≠ v ∧ M u x) x = (members M x).erase v := by
  ext
  simp

variable [Fintype V] [Enum V] [DecidableEq V]

def erase_mask (h : Into (Bank.of M) G) (v : V) :
    Makes G (Fintype.card V*2) (Bank.of fun u x => u ≠ v ∧ M u x) :=
  make _ fun u => (Has.lit G (u ≠ v)).bin (member h u) And

def walk_gates (e : Edges G k H E) (h : Into (Bank.of M) G) : (r : ℕ) →
    Makes G (r*walkLayer (Fintype.card V) k)
      (Bank.of fun v x => v ∈ starts (E x) (members M x) r)
  | 0 => (Makes.read ((Into.of fun _ _ => by simp [starts]).trans h)).mono (Nat.zero_le _)
  | r+1 =>
    let R : V → Wire X := fun v x => v ∈ starts (E x) (members M x) r
    let old : Into G (G ∪ Bank.of R) := Into.left
    let arc (u v : V) := (member (G := G ∪ Bank.of R) Into.right v).bin
      ((e.arc u v).weaken old) And
    ((walk_gates e h r).keep (make _ fun u =>
      (((member h u).weaken old).bin (any _ (arc u)) And).convert
        (by simp [starts,R]))).mono (le_of_eq (by unfold walkLayer; ring))

def pairCost (n t : ℕ) := n*(n*(t+5)+4)+2
def cleanCost (n t L : ℕ) := pairCost n t + ((L+1)*walkLayer n t + (n*2+2)) + 1

def clean_gates (e : Edges G k H E) (h : Into (Bank.of M) G) (L : ℕ) :
    Has G (cleanCost (Fintype.card V) k L)
      (fun x => Clean (H x) (E x) L (members M x)) :=
  let n := Fintype.card V
  let R : V → Wire X := fun v x => v ∈ starts (E x) (members M x) (L+1)
  let arc (u v : V) := (member h u).bin ((member h v).bin
    (e.pair u v).neg (fun p q => p → q)) (fun p q => p → q)
  let check : Has G (pairCost n k) (fun x => ∀ u ∈ members M x, ∀ v ∈ members M x, ¬H x u v) :=
    ((every _ (fun u => every _ (arc u))).convert fun _ => by
      simp only [mem_members]
      exact ⟨fun a u hu v hv => a u v hu hv,fun a u v hu hv => a u hu v hv⟩).mono (by
      unfold pairCost n
      simp only [zero_add]
      nlinarith)
  let empty : Has (G ∪ Bank.of R) (n*2+2) (fun x => starts (E x) (members M x) (L+1) = ∅) :=
    ((any _ (member (G := G ∪ Bank.of R) Into.right)).neg.convert fun _ =>
      not_nonempty_iff_eq_empty).mono (by unfold n; omega)
  check.bin ((walk_gates e h (L+1)).thenBit empty) And

end ATSPCore.Circuit
