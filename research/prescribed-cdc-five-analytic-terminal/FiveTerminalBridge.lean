import AmbientCatalogue
import RichPropagation

namespace MarkedTreeCut.FivePalette

abbrev Point := Fin 4 → Color

noncomputable def profileFin (b : Branch (Fin 5)) : Finset Point := by
  classical
  exact Finset.univ.filter (· ∈ profile b)

theorem mem_profileFin (b : Branch (Fin 5)) (q : Point) :
    q ∈ profileFin b ↔ q ∈ profile b := by
  classical
  simp [profileFin]

def forkOne (z : Point × Point) : Point :=
  map4 Lmap z.1 + map4 Rmap z.2

def forkTwo (z : Point × Point) : Point := map4 swapMap (forkOne z)

theorem profileFin_fork (a b : Branch (Fin 5)) :
    profileFin (.fork a b) =
      ((profileFin a ×ˢ profileFin b).image forkOne) ∪
      ((profileFin a ×ˢ profileFin b).image forkTwo) := by
  classical
  ext q
  simp only [mem_profileFin,normalized_fork,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨u,hu,v,hv,h|h⟩
    · exact .inl ⟨(u,v),Finset.mem_product.mpr
        ⟨(mem_profileFin a u).mpr hu,(mem_profileFin b v).mpr hv⟩,h.symm⟩
    · exact .inr ⟨(u,v),Finset.mem_product.mpr
        ⟨(mem_profileFin a u).mpr hu,(mem_profileFin b v).mpr hv⟩,h.symm⟩
  · rintro (⟨⟨u,v⟩,m,h⟩|⟨⟨u,v⟩,m,h⟩)
    · have e := Finset.mem_product.mp m
      exact ⟨u,(mem_profileFin _ _).mp e.1,v,(mem_profileFin _ _).mp e.2,.inl h.symm⟩
    · have e := Finset.mem_product.mp m
      exact ⟨u,(mem_profileFin _ _).mp e.1,v,(mem_profileFin _ _).mp e.2,.inr h.symm⟩

noncomputable def profileSize (b : Branch (Fin 5)) : Nat := (profileFin b).card

theorem profileSize_fork (a b : Branch (Fin 5)) :
    profileSize (.fork a b) ≤ 2*profileSize a*profileSize b := by
  classical
  unfold profileSize
  rw [profileFin_fork]
  exact two_orientation_card _ _ _ _

theorem color_two : ∀ a : Color, a+a=0 := by decide

/-- The only substantive inputs are catalogue membership closure and
an exact terminal table with its verified size gap. -/
theorem has_flow_of_five_terminal
   (represented : Branch (Fin 5) → Prop)
   (leaf_row : ∀ i, represented (.leaf i))
   (closed : ∀ a b z, Obstruction (.fork a b) z Color →
     ¬rich a → ¬rich b → represented a → represented b → represented (.fork a b))
   (table : ∀ x y, Obstruction x y Color → represented x → represented y →
     ((¬rich x) ∧ rich y ∧ profileSize x ≤ 8 ∧ 248 ≤ profileSize y) ∨
     ((¬rich y) ∧ rich x ∧ profileSize y ≤ 8 ∧ 248 ≤ profileSize x))
   (x y : Branch (Fin 5)) (h : Robust x y) : ZeroJoin x y Color := by
  classical
  refine robust_has_flow_of_ambient_catalogue color_two
    (fun t => ¬rich t) represented profileSize leaf_thin leaf_row
    (fun a b _ _ h => no_inherited_thin a b h) closed ?_ profileSize_fork ?_ x y h
  · intro a b z ho hh
    rcases hh with ha|hb
    · exact inherited_against_rich a b z ho (.inl (not_not.mp ha))
    · exact inherited_against_rich a b z ho (.inr (not_not.mp hb))
  · intro a b ho ha hb
    rcases table a b ho ha hb with h|h
    · exact .inl ⟨h.1,not_not.mpr h.2.1,h.2.2⟩
    · exact .inr ⟨h.1,not_not.mpr h.2.1,h.2.2⟩

#print axioms profileSize_fork
#print axioms has_flow_of_five_terminal
end MarkedTreeCut.FivePalette
