import URMOriginalLift
import URMSchedule

namespace URMForestLift.Reduction.Numbering
open Finset Summary.Bits
open scoped Classical
noncomputable section
variable {V A C : Type} {t n k : ℕ}

theorem separate_slots {l : A → Option V} {r : C → Option V}
    (hl : PartialInjection l) (hr : PartialInjection r)
    (dis : ∀ i j v, l i = some v → r j = some v → False) :
    PartialInjection (Sum.elim l r) := by
  rintro (i|i) (j|j) v x y
  · exact congrArg Sum.inl (hl i j v x y)
  · exact (dis i j v x y).elim
  · exact (dis j i v y x).elim
  · exact congrArg Sum.inr (hr i j v x y)

/-- Only the original boundary is searched. Slots reserved for other
vertices and unused padding have no original name. -/
def fromBag (B : Finset V) (f : V → Fin (t+1)) (i : Fin (t+1)) : Option V :=
  if h : ∃ v ∈ B, f v = i then some (Classical.choose h) else none

theorem fromBag_iff {B : Finset V} {f : V → Fin (t+1)}
    (fit : Program.InjectiveOnBag B f) (i : Fin (t+1)) (x : V) :
    fromBag B f i = some x ↔ x ∈ B ∧ f x = i := by
  unfold fromBag
  split
  next h =>
    obtain ⟨mem,eq⟩ := Classical.choose_spec h
    rw [Option.some.injEq]
    exact ⟨by intro e; subst x; exact ⟨mem,eq⟩,fun hx => fit _ mem _ hx.1 (eq.trans hx.2.symm)⟩
  next h => exact ⟨by simp,fun hx => (h ⟨x,hx⟩).elim⟩

def privateSlots (l : Fin n → V) (r : Fin k → V) :=
  Sum.elim (some ∘ l) (some ∘ r)

def decodeSlots (B : Finset V) (f : V → Fin (t+1)) (l : Fin n → V) (r : Fin k → V) :=
  Sum.elim (fromBag B f) (privateSlots l r) ∘ (RowJoin.embed (t+1) n k).symm

theorem decode_bag {B : Finset V} {f : V → Fin (t+1)}
    (fit : Program.InjectiveOnBag B f) (l : Fin n → V) (r : Fin k → V) (x : V) (hx : x ∈ B) :
    decodeSlots B f l r (RowJoin.embed (t+1) n k (.inl (f x))) = some x := by
  rw [decodeSlots,Function.comp_apply,Equiv.symm_apply_apply]
  exact (fromBag_iff fit _ _).mpr ⟨hx,rfl⟩

theorem decode_inj {B : Finset V} {f : V → Fin (t+1)} (fit : Program.InjectiveOnBag B f)
    {l : Fin n → V} {r : Fin k → V} (hl : Function.Injective l) (hr : Function.Injective r)
    (offL : ∀ i, l i ∉ B) (offR : ∀ j, r j ∉ B) (dis : ∀ i j, l i ≠ r j) :
    PartialInjection (decodeSlots B f l r) := by
  have bag : PartialInjection (fromBag B f) := fun i j v x y =>
    ((fromBag_iff fit i v).mp x).2.symm.trans ((fromBag_iff fit j v).mp y).2
  have priv : PartialInjection (privateSlots l r) := by
    apply separate_slots
    · exact fun i j v x y => hl (Option.some.inj (x.trans y.symm))
    · exact fun i j v x y => hr (Option.some.inj (x.trans y.symm))
    · exact fun i j v x y => dis i j (Option.some.inj (x.trans y.symm))
  have apart (i j v) (x : fromBag B f i = some v) (y : privateSlots l r j = some v) : False := by
    have mem := ((fromBag_iff fit i v).mp x).1
    cases j with
    | inl j => exact offL j ((show l j = v from Option.some.inj y).symm ▸ mem)
    | inr j => exact offR j ((show r j = v from Option.some.inj y).symm ▸ mem)
  intro i j v x y
  apply (RowJoin.embed (t+1) n k).symm.injective
  exact separate_slots bag priv apart _ _ v x y

def singleName (e : V) : Fin 1 ≃ ↥({e} : Set V) where
  toFun := fun _ => ⟨e,rfl⟩
  invFun := fun _ => 0
  left_inv := fun _ => Subsingleton.elim _ _
  right_inv := fun x => Subtype.ext (Set.mem_singleton_iff.mp x.property).symm

end
end URMForestLift.Reduction.Numbering
#print axioms URMForestLift.Reduction.Numbering.separate_slots
#print axioms URMForestLift.Reduction.Numbering.fromBag_iff
#print axioms URMForestLift.Reduction.Numbering.decode_bag
#print axioms URMForestLift.Reduction.Numbering.decode_inj
