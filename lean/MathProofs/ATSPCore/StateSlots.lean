import MathProofs.ATSPCore.Tabulate

/-! Number a nonempty state by the exit cursor and an optional last
letter. The empty state needs only one slot, regardless of the alphabet. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

open Packing
variable {es : List V} {Q : Finset V}

abbrev Slot (es : List V) (Q : Finset V) := Option (Fin es.length × Option ↥Q)

def stateOf (es : List V) (Q : Finset V) : Slot es Q → State es Q
  | none => endState es Q
  | some (i,z) => ⟨_,state_at es Q i.val z⟩

lemma slot_length (i : Fin es.length) (z : Option ↥Q) :
    (stateOf es Q (some (i,z))).val.length = es.length - i.val := by
  have h (l : List V) : (pending l (z.map Subtype.val)).length = l.length := by
    cases l <;> simp [pending,initial]
  exact (h _).trans (List.length_drop ..)

lemma slot_ne (i : Fin es.length) (z : Option ↥Q) :
    stateOf es Q (some (i,z)) ≠ stateOf es Q none := by
  intro e
  have h := slot_length i z
  rw [e] at h
  change 0 = _ at h
  omega

lemma last_unique (h : ∀ x ∈ es, x ∉ Q) (i : Fin es.length) (y z : Option ↥Q)
    (e : stateOf es Q (some (i,y)) = stateOf es Q (some (i,z))) : y = z := by
  have r := congrArg Subtype.val e
  change pending (es.drop i.val) (y.map Subtype.val) =
    pending (es.drop i.val) (z.map Subtype.val) at r
  cases g : es.drop i.val with
  | nil =>
    have t := congrArg List.length g
    rw [List.length_drop,List.length_nil] at t
    omega
  | cons x l =>
    have nx := h x (List.mem_of_mem_drop (by rw [g]; simp : x ∈ es.drop i.val))
    rw [g] at r
    have b : (y.map Subtype.val).getD x = (z.map Subtype.val).getD x :=
      congrArg Prod.snd (List.cons.inj r).1
    cases y with
    | none =>
      cases z with
      | none => rfl
      | some u => exact (nx ((show x = u.val from b).symm ▸ u.property)).elim
    | some u =>
      cases z with
      | none => exact (nx ((show u.val = x from b) ▸ u.property)).elim
      | some v => exact congrArg some (Subtype.ext b)

theorem slots (h : ∀ x ∈ es, x ∉ Q) : Function.Bijective (stateOf es Q) := by
  constructor
  · rintro (_|⟨i,y⟩) (_|⟨j,z⟩) e
    · rfl
    · exact (slot_ne j z e.symm).elim
    · exact (slot_ne i y e).elim
    have len := slot_length i y
    rw [e,slot_length] at len
    have eq : i = j := Fin.ext (by omega)
    subst j
    rw [last_unique h i y z e]
  rintro ⟨l,hl⟩
  obtain ⟨⟨i,z⟩,_,rfl⟩ := mem_image.mp hl
  by_cases g : i.val < es.length
  · exact ⟨some (⟨i.val,g⟩,z),rfl⟩
  refine ⟨none,Subtype.ext ?_⟩
  change [] = pending (es.drop i.val) (z.map Subtype.val)
  rw [List.drop_eq_nil_of_le (by omega)]
  rfl

variable [Fintype V]

def positions (P : Parts V) : Slot P.exits.toList P.letters ≃ Place P :=
  Equiv.ofBijective (stateOf _ _) (slots (by
    intro x hx
    exact fun hy => (mem_sdiff.mp hy).2 (mem_sdiff.mp (mem_toList.mp hx)).1))

theorem state_count (P : Parts V) :
    Fintype.card (Place P) = P.exits.card*(P.letters.card+1)+1 := by
  rw [← Fintype.card_congr (positions P)]
  simp only [Slot,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe,length_toList]

end ATSPCore.Meter
