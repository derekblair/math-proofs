import MathProofs.HasseJump.AnnotationWords
import MathProofs.HasseJump.Recovery

/-! # The named endpoints of open slots

Each colour has one register per direction. A first match makes writing
registers total even for malformed choices. On a feasible selection the
registers recover precisely the ports and do not depend on tie breaking.
-/

namespace HasseJump.Clique.Verifier.Weighted
open Term Finset HasseTreedepth

abbrev Bank (V K : Type) := Bool → K → Option V

variable {V K : Type} [DecidableEq V] [DecidableEq K]

def save (xs : List V) (t : Term V K) (a : Bool → Finset V) : Bank V K :=
  fun b i => xs.find? fun x => decide (x ∈ a b ∧ t.color x = i)

def load (t : Term V K) (a : Bank V K) (b : Bool) : Finset V :=
  t.verts.filter fun x => a b (t.color x) = some x

/-- Remove consumed slots on the first side of an ordered pair of children. -/
def remaining (l r : Term V K) (a : Bank V K) (out back : V → V → Bool)
    (b : Bool) : Finset V :=
  (load l a b).filter fun x => ¬ ∃ y ∈ r.verts, (if b then out x y else back y x) = true

variable [Fintype V] {xs : List V} {t l r : Term V K} {S : V → V → Bool}
  {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt] {D : V → V → Prop}

def bank (xs : List V) (t : Term V K) (S : V → V → Bool) := save xs t (ports t S)

theorem load_bank (all : ∀ x, x ∈ xs) (ctx : t.Context true D)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) (ok : Feasible (coversB lt) S) :
    load t (bank xs t S) = ports t S := by
  funext b
  ext x
  rw [load,mem_filter,bank,save]
  constructor
  · intro h
    have hit := List.find?_some h.2
    simp only [decide_eq_true_eq] at hit
    exact hit.1
  · intro hx
    refine ⟨(mem_filter.mp hx).1,?_⟩
    cases e : xs.find? (fun z => decide (z ∈ ports t S b ∧ t.color z = t.color x)) with
    | none => exact (List.find?_eq_none.mp e x (all x) (decide_eq_true ⟨hx,rfl⟩)).elim
    | some y =>
      have hy := List.find?_some e
      simp only [decide_eq_true_eq] at hy
      exact congrArg some (port_unique ctx.outside (covers_arc reach)
        (fun u v h => (reach u v).mpr (.single h)) ok b hy.1 hx hy.2)

def crossing (l r : Term V K) (a b : Bank V K) (p : Panel K) (x y : V) : Bool :=
  decide (x ∈ load l a true ∧ y ∈ load r b false ∧ p (l.color x) (r.color y) = true)

theorem crossing_eq (all : ∀ x, x ∈ xs) (left : l.Context true D) (right : r.Context true D)
    (sep : ∀ x ∈ l.verts, x ∉ r.verts)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) (ok : Feasible (coversB lt) S)
    {x y : V} (hx : x ∈ l.verts) (hy : y ∈ r.verts) :
    crossing l r (bank xs l S) (bank xs r S) (panel l r S) x y = S x y := by
  apply Bool.eq_iff_iff.mpr
  rw [crossing,decide_eq_true_eq,load_bank all left reach ok,load_bank all right reach ok]
  exact (read_cross left.outside right.outside (covers_arc reach)
    (fun u v h => (reach u v).mpr (.single h)) sep ok hx hy).symm

theorem remaining_eq (all : ∀ x, x ∈ xs) (ctx : l.Context true D)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) (ok : Feasible (coversB lt) S)
    (union : t.verts = l.verts ∪ r.verts) {out back : V → V → Bool}
    (ho : ∀ x ∈ l.verts, ∀ y ∈ r.verts, out x y = S x y)
    (hi : ∀ y ∈ r.verts, ∀ x ∈ l.verts, back y x = S y x) (b : Bool) :
    remaining l r (bank xs l S) out back b = l.verts ∩ ports t S b := by
  ext x
  rw [remaining,load_bank all ctx reach ok,mem_filter,mem_inter]
  by_cases hx : x ∈ l.verts
  · rw [and_iff_right hx,ports_split (u := l) (v := r) ok union hx b]
    apply and_congr_right
    intro _
    apply not_congr
    apply exists_congr
    intro y
    apply and_congr_right
    intro hy
    rw [ho x hx y hy,hi y hy x hx]
  · exact iff_of_false (fun h => hx (mem_filter.mp h.1).1) (fun h => hx h.1)

end HasseJump.Clique.Verifier.Weighted
