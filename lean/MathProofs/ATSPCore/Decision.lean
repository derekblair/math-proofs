import MathProofs.ATSPCore.Gates
import MathProofs.ATSPCore.Shrink

/-! Unroll the walk test, sharing the complete preceding layer of
n bits before starting any output of the next layer. -/
namespace ATSPCore.Circuit
open Finset
open scoped Classical

variable {X V : Type} {G D : Bank X} {k l : ℕ} {S : X → Finset V}
  {H E : X → V → V → Prop}

def mask (S : X → Finset V) : Bank X := Set.range fun v => fun x => v ∈ S x

lemma member (h : mask S ⊆ G) (v : V) : Has G 0 (fun x => v ∈ S x) :=
  Has.input (h ⟨v,rfl⟩)

lemma selfMask (G : Bank X) (S : X → Finset V) : mask S ⊆ G ∪ mask S :=
  Set.subset_union_right

lemma Makes.keep (h : Makes G k D) (u : Makes (G ∪ D) l (mask S)) :
    Makes G (k+l) (mask S) := h.both.trans u

lemma mask_free (h : mask S ⊆ G) : Makes G 0 (mask S) := ⟨0,le_rfl,_,.start,h⟩

lemma erase_mask [Fintype V] (h : mask S ⊆ G) (v : V) :
    Makes G (Fintype.card V*2) (mask (fun x => (S x).erase v)) := by
  apply make
  intro u
  exact ((Has.lit G (u ≠ v)).bin (member h u) And).convert (by simp)

structure Edges (G : Bank X) (t : ℕ) (H E : X → V → V → Prop) : Prop where
  pair : ∀ u v, Has G t (fun x => H x u v)
  arc : ∀ u v, Has G t (fun x => E x u v)

lemma Edges.weaken (e : Edges G k H E) (i : G ⊆ D) : Edges D k H E :=
  ⟨fun u v => (e.pair u v).weaken i,fun u v => (e.arc u v).weaken i⟩

def walkLayer (n t : ℕ) := n*(n*(t+2)+2)

variable [Fintype V]

theorem walk_gates (e : Edges G k H E) (h : mask S ⊆ G) (r : ℕ) :
    Makes G (r*walkLayer (Fintype.card V) k) (mask fun x => starts (E x) (S x) r) := by
  induction r with
  | zero => rw [zero_mul]; exact mask_free h
  | succ r ih =>
    let R := fun x => starts (E x) (S x) r
    let B := G ∪ mask R
    have old : G ⊆ B := Set.subset_union_left
    have arc (u v : V) := (member (selfMask G R) v).bin ((e.arc u v).weaken old) And
    rw [Nat.succ_mul]
    apply ih.keep
    apply make
    intro u
    have bit := ((member h u).weaken old).bin (any _ (arc u)) And
    simp only [zero_add] at bit
    exact bit.convert (by simp [starts,R])

def pairCost (n t : ℕ) := n*(n*(t+5)+4)+2
def cleanCost (n t L : ℕ) := pairCost n t + ((L+1)*walkLayer n t + (n*2+2)) + 1

theorem clean_gates (e : Edges G k H E) (h : mask S ⊆ G) (L : ℕ) :
    Has G (cleanCost (Fintype.card V) k L)
      (fun x => Clean (H x) (E x) L (S x)) := by
  let n := Fintype.card V
  let R := fun x => starts (E x) (S x) (L+1)
  have arc (u v : V) := (member h u).bin ((member h v).bin
    (e.pair u v).neg (fun p q => p → q)) (fun p q => p → q)
  have test := every _ (fun u => every _ (arc u))
  have check : Has G (pairCost n k) (fun x => ∀ u ∈ S x, ∀ v ∈ S x, ¬H x u v) := by
    refine (test.convert (q := fun x => ∀ u ∈ S x, ∀ v ∈ S x, ¬H x u v) ?_).mono ?_
    · intro x
      exact ⟨fun a u hu v hv => a u v hu hv,fun a u v hu hv => a u hu v hv⟩
    unfold pairCost n
    simp only [zero_add]
    nlinarith
  have walk := walk_gates e h (L+1)
  have empty : Has (G ∪ mask R) (n*2+2) (fun x => R x = ∅) := by
    have d := (any _ (member (selfMask G R))).neg
    apply (d.convert (q := fun x => R x = ∅) ?_).mono
    · unfold n; omega
    exact fun x => not_nonempty_iff_eq_empty
  exact check.bin (walk.thenBit empty) And

end ATSPCore.Circuit
