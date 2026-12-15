import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite oriented graphs and local descent

All counts used in the inequalities are integers. The graph model has at most
one arc per unordered pair. Asymmetry also excludes loops.
-/

noncomputable section
open Finset
open scoped Classical

namespace CHLocal

structure Digraph (V : Type) where
  arc : V → V → Prop
  asymm : ∀ ⦃x y⦄, arc x y → ¬ arc y x

namespace Digraph

variable {V : Type} (D : Digraph V)

def TriangleFree : Prop := ∀ ⦃x y z⦄, D.arc x y → D.arc y z → ¬ D.arc z x

def induce (s : Finset V) : Digraph ↥s where
  arc x y := D.arc x.val y.val
  asymm := fun _ _ h => D.asymm h

theorem induce_free (h : D.TriangleFree) (s : Finset V) : (D.induce s).TriangleFree :=
  fun _ _ _ hxy hyz => h hxy hyz

variable [Fintype V]

def order (_ : Digraph V) : ℤ := Fintype.card V

def out (x : V) := univ.filter (D.arc x)
def incoming (x : V) := univ.filter fun y => D.arc y x

@[simp] theorem mem_out {x y : V} : y ∈ D.out x ↔ D.arc x y := by simp [out]
@[simp] theorem mem_incoming {x y : V} : y ∈ D.incoming x ↔ D.arc y x := by simp [incoming]

def outDegree (x : V) : ℤ := (D.out x).card
def inDegree (x : V) : ℤ := (D.incoming x).card
def arcs : ℤ := ∑ x, D.outDegree x
def common (x y : V) : ℤ := (D.out x ∩ D.out y).card

/-- The default value only affects empty sets. -/
def minimumOn (s : Finset V) (f : V → ℤ) : ℤ :=
  if h : s.Nonempty then s.inf' h f else 0

def delta : ℤ := minimumOn univ D.outDegree
def localMin (x : V) : ℤ := minimumOn (D.out x) (D.common x)

def spread : ℤ := ∑ x, ∑ y ∈ D.out x, (D.common x y - D.localMin x)

/-- An induced triple with a single arc has a unique ordered arc and
a unique third vertex, unrelated to both endpoints. -/
def unrelated (x z : V) := ¬ D.arc x z ∧ ¬ D.arc z x

def singles : ℤ :=
  ∑ x, ∑ y ∈ D.out x,
    ((univ.filter fun z => D.unrelated x z ∧ D.unrelated y z).card : ℤ)

/-- The ordered arc goes from source to middle. A common successor
is a sink. Each transitive triple has just one such ordering. -/
def transitive : ℤ := ∑ x, ∑ y ∈ D.out x, D.common x y

def Counterexample : Prop :=
  Nonempty V ∧ D.TriangleFree ∧ ∀ x, D.order ≤ 3 * D.outDegree x

/-- Compare with all finite oriented graphs, without imposing regularity. -/
def Smallest : Prop :=
  D.Counterexample ∧ ∀ (W : Type) [Fintype W] (H : Digraph W),
    H.Counterexample → Fintype.card V ≤ Fintype.card W

theorem delta_le (x : V) : D.delta ≤ D.outDegree x := by
  rw [delta, minimumOn, dite_eq_left (show (univ : Finset V).Nonempty from ⟨x, mem_univ _⟩)]
  exact inf'_le _ (mem_univ x)

theorem delta_attained (h : Nonempty V) : ∃ x, D.delta = D.outDegree x := by
  have hu : (univ : Finset V).Nonempty := h.elim fun x => ⟨x, mem_univ x⟩
  rw [delta, minimumOn, dite_eq_left hu]
  obtain ⟨x, _, hx⟩ := exists_mem_eq_inf' hu D.outDegree
  exact ⟨x, hx⟩

theorem localMin_le {x y : V} (h : y ∈ D.out x) : D.localMin x ≤ D.common x y := by
  rw [localMin, minimumOn, dite_eq_left (show (D.out x).Nonempty from ⟨y, h⟩)]
  exact inf'_le _ h

theorem localMin_attained {x : V} (h : (D.out x).Nonempty) :
    ∃ y ∈ D.out x, D.localMin x = D.common x y := by
  rw [localMin, minimumOn, dite_eq_left h]
  exact exists_mem_eq_inf' h _

theorem order_pos (h : D.Counterexample) : 0 < D.order := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr h.1
  unfold order
  omega

theorem threshold (h : D.Counterexample) : D.order ≤ 3 * D.delta := by
  obtain ⟨x, hx⟩ := D.delta_attained h.1
  rw [hx]
  exact h.2.2 x

theorem counterexample_iff :
    D.Counterexample ↔ Nonempty V ∧ D.TriangleFree ∧ D.order ≤ 3 * D.delta := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, D.threshold h⟩
  · rintro ⟨hne, ht, hd⟩
    exact ⟨hne, ht, fun x => hd.trans (mul_le_mul_of_nonneg_left (D.delta_le x) (by decide))⟩

theorem out_nonempty (h : D.Counterexample) (x : V) : (D.out x).Nonempty := by
  have hx := h.2.2 x
  have hn := D.order_pos h
  unfold outDegree at hx
  exact card_pos.mp (by omega)

theorem smaller (x : V) : Fintype.card ↥(D.out x) < Fintype.card V := by
  rw [Fintype.card_coe]
  apply card_lt_univ_of_notMem (x := x)
  intro hx
  have e := D.mem_out.mp hx
  exact D.asymm e e

/-- The internal degree really counts the common successors in the original graph. -/
theorem induced_degree (x : V) (y : ↥(D.out x)) :
    (D.induce (D.out x)).outDegree y = D.common x y.val := by
  unfold outDegree common
  apply congrArg Nat.cast
  refine card_bij (fun z _ => z.val) ?_ ?_ ?_
  · intro z hz
    exact mem_inter.mpr ⟨z.property, D.mem_out.mpr ((D.induce _).mem_out.mp hz)⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro z hz
    obtain ⟨hx, hy⟩ := mem_inter.mp hz
    exact ⟨⟨z, hx⟩, (D.induce _).mem_out.mpr (D.mem_out.mp hy), rfl⟩

theorem descend (h : D.Counterexample) {x : V} (hx : D.outDegree x ≤ 3 * D.localMin x) :
    (D.induce (D.out x)).Counterexample := by
  obtain ⟨y, hy⟩ := D.out_nonempty h x
  refine ⟨⟨⟨y, hy⟩⟩, D.induce_free h.2.1 _, ?_⟩
  intro z
  rw [order, Fintype.card_coe, D.induced_degree]
  exact hx.trans (mul_le_mul_of_nonneg_left (D.localMin_le z.property) (by decide))

theorem local_bound (h : D.Smallest) (x : V) : 3 * D.localMin x ≤ D.outDegree x - 1 := by
  by_contra! hbad
  have hsm := D.descend h.1 (x := x) (by omega)
  exact (D.smaller x).not_ge (h.2 _ _ hsm)

end Digraph
end CHLocal
