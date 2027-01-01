import URMIncScan

namespace URMForestLift.Reduction.Incidence
open Numbering Finset
variable {E U V W : Type} {f : V → U} {p q r : E → V × V} {w : E → W}
    {s t d : E → Prop} {a c : Set E}

theorem split_net (both : ∀ i, s i ↔ t i ∨ d i)
    (left : ∀ i, t i → p i = q i) (right : ∀ i, d i → p i = r i) :
    net p w s f = plus (net q w t f) (net r w d f) := by
  funext u v b
  apply propext
  constructor
  · rintro ⟨i,hi,h,e⟩
    rcases (both i).mp hi with hit|hit
    · rw [left i hit] at e
      exact .inl ⟨i,hit,h,e⟩
    · rw [right i hit] at e
      exact .inr ⟨i,hit,h,e⟩
  · rintro (⟨i,hi,h,e⟩|⟨i,hi,h,e⟩)
    · exact ⟨i,(both i).mpr (.inl hi),h,by rw [left i hi]; exact e⟩
    · exact ⟨i,(both i).mpr (.inr hi),h,by rw [right i hi]; exact e⟩

theorem split_scan {g : Tree E V} [LinearOrder E]
    (dis : Disjoint (↑g.edges : Set E) c)
    (sub : ∀ i, s i → i ∈ (↑g.edges ∪ c : Set E)) :
    net (splice g p) w s f =
      plus (part g w s f) (net p w (fun i => i ∈ c ∧ s i) f) := by
  apply split_net
  · intro i
    exact ⟨fun hi => Or.imp (fun h => ⟨h,hi⟩) (fun h => ⟨h,hi⟩) (sub i hi),
      fun h => h.elim And.right And.right⟩
  · exact fun i hi => if_pos hi.1
  · exact fun i hi => if_neg (fun hit => Set.disjoint_left.mp dis hit hi.1)

theorem split_full {g : Tree E V} (old : (↑g.edges : Set E) ⊆ a)
    (sub : ∀ i, t i → i ∈ a ∪ c) (ret : ∀ i ∈ a, t i → i ∈ g.edges)
    (pairs : ∀ i ∈ a, q i = g.ends i) :
    net q w t f = plus (part g w t f) (net q w (fun i => i ∈ c ∧ t i) f) := by
  apply split_net
  · intro i
    exact ⟨fun hi => Or.imp (fun h => ⟨ret i h hi,hi⟩) (fun h => ⟨h,hi⟩) (sub i hi),
      fun h => h.elim And.right And.right⟩
  · exact fun i hi => pairs i (old hi.1)
  · exact fun _ _ => rfl

variable {m : ℕ} [LinearOrder U] [Fintype U]
    {P : Fin m → U × U} {S : Fin m → ℕ ×ₗ Bool} {z : E → Cut.Score}
    {φ : ℚ ↪o ℚ}

def Aligned (view : Presentation P S p z a) (φ : ℚ ↪o ℚ) :=
  ∀ i, z (view.name i).val = scaled φ (S i)

theorem present_net (view : Presentation P S p z a) (scores : Aligned view φ)
    (sub : ∀ i, s i → i ∈ a) (copy : ∀ i, s (view.name i).val ↔ decision P S i) :
    net P (scaled φ ∘ S) (decision P S) (padded view.slot) =
      net p z s (Sum.inl : V → V ⊕ U) := by
  funext u v b
  apply propext
  constructor
  · rintro ⟨i,hi,h,e⟩
    exact ⟨_,(copy i).mpr hi,(scores i).trans h,
      chain_same (reverse_same (padded_pair _ _ (view.ends i))) e⟩
  · rintro ⟨j,hj,h,e⟩
    obtain ⟨i,ei⟩ := view.name.surjective ⟨j,sub j hj⟩
    have be : (view.name i).val = j := congrArg Subtype.val ei
    subst j
    exact ⟨i,(copy i).mp hj,(scores i).symm.trans h,chain_same (padded_pair _ _ (view.ends i)) e⟩

abbrev original (V U : Type) : V → V ⊕ U := Sum.inl

omit [LinearOrder U] [Fintype U] in
theorem inl_inj : Function.Injective (original V U) := fun _ _ h => Sum.inl.inj h

end URMForestLift.Reduction.Incidence
#print axioms URMForestLift.Reduction.Incidence.split_net
#print axioms URMForestLift.Reduction.Incidence.split_scan
#print axioms URMForestLift.Reduction.Incidence.split_full
#print axioms URMForestLift.Reduction.Incidence.present_net
#print axioms URMForestLift.Reduction.Incidence.inl_inj
