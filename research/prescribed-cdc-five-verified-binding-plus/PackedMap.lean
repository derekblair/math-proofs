import WordRows

namespace TripodClosurePure
open TripodTerminal

theorem contains_singleton (i j : Nat) (hi : i<256) (hj : j<256) :
    (singleton i).contains j=true ↔ i=j := by
  have a : i/16<16 := by omega
  have b : j/16<16 := by omega
  have c : j%16<16 := Nat.mod_lt _ (by decide)
  have d : i%16<16 := Nat.mod_lt _ (by decide)
  have dj : j=16*(j/16)+(j%16) := by omega
  have z :
      (addRow' zero (i/16) ((1 : UInt16) <<< (i%16).toUInt16)).contains j =
        (if i/16=j/16 then has16 ((1 : UInt16) <<< (i%16).toUInt16) (j%16).toUInt64 else false) := by
    have h := contains_addRow zero (i/16) (j/16) (j%16) a b c
      ((1 : UInt16) <<< (i%16).toUInt16)
    rw [←dj,contains_zero,Bool.false_or] at h
    exact h
  unfold singleton
  rw [z,has16_one_shift]
  · by_cases h : i/16=j/16
    · simp only [h,if_true,beq_iff_eq]
      have hh1 : ((i%16).toUInt16.toUInt64).toNat=i%16 := by simp [Nat.mod_eq_of_lt (show i%16<2^16 by omega)]
      have hh2 : (j%16).toUInt64.toNat=j%16 := by simp [Nat.mod_eq_of_lt (show j%16<2^64 by omega)]
      rw [←UInt64.toNat_inj,hh1,hh2]
      omega
    · simp only [h,if_false,Bool.false_eq_true,false_iff]
      intro eq
      exact h (congrArg (· / 16) eq)
  · exact UInt16.lt_iff_toNat_lt.mpr (by simpa [Nat.mod_eq_of_lt (show i%16<2^16 by omega)] using d)
  · exact UInt64.lt_iff_toNat_lt.mpr (by simpa [Nat.mod_eq_of_lt (show j%16<2^64 by omega)] using c)

def mapStep (f : Flux) (g : Nat → Nat) (r : Flux) (i : Nat) : Flux :=
  if f.contains i then orFlux r (singleton (g i)) else r

def mapReference (f : Flux) (g : Nat → Nat) : Flux :=
  (List.range 256).foldl (mapStep f g) zero

private theorem map_fold (f : Flux) (g : Nat → Nat) (l : List Nat) (r : Flux)
    (j : Nat) (hj : j<256) (ok : ∀ x∈l, g x<256) :
    (l.foldl (mapStep f g) r).contains j=true ↔
      r.contains j=true ∨ ∃ i∈l, f.contains i=true ∧ g i=j := by
  induction l generalizing r with
  | nil => simp
  | cons i l ih =>
    have gi := ok i (by simp)
    have rest : ∀ x∈l, g x<256 := fun x hh => ok x (by simp [hh])
    simp only [List.foldl_cons, ih _ rest, List.mem_cons]
    by_cases h : f.contains i=true
    · simp only [mapStep,h,if_true,contains_orFlux,Bool.or_eq_true,contains_singleton _ _ gi hj]
      constructor
      · rintro ((hr|he)|⟨x,hx,hf,hg⟩)
        · exact Or.inl hr
        · exact Or.inr ⟨i,Or.inl rfl,h,he⟩
        · exact Or.inr ⟨x,Or.inr hx,hf,hg⟩
      · rintro (hr|⟨x,(rfl|hx),hf,hg⟩)
        · exact Or.inl (Or.inl hr)
        · exact Or.inl (Or.inr hg)
        · exact Or.inr ⟨x,hx,hf,hg⟩
    · simp only [mapStep,h,if_neg]
      constructor
      · rintro (hr|⟨x,hx,hf,hg⟩)
        · exact Or.inl hr
        · exact Or.inr ⟨x,Or.inr hx,hf,hg⟩
      · rintro (hr|⟨x,(rfl|hx),hf,hg⟩)
        · exact Or.inl hr
        · exact (h hf).elim
        · exact Or.inr ⟨x,hx,hf,hg⟩

theorem mapReference_exact (f : Flux) (g : Nat → Nat)
    (lim : ∀ i<256, g i<256) (j : Nat) (hj : j<256) :
    (mapReference f g).contains j=true ↔ ∃ i<256, f.contains i=true ∧ g i=j := by
  unfold mapReference
  rw [map_fold _ _ _ _ _ hj (fun i hi => lim i (List.mem_range.mp hi)),contains_zero]
  simp [List.mem_range]

#print axioms contains_singleton
#print axioms mapReference_exact
end TripodClosurePure
