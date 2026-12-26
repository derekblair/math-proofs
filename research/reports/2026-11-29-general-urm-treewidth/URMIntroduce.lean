import URMRowForest

namespace URMForestLift.Reduction.Summary.Bits

variable {b n m : ℕ}

/-- With a fixed set of bag slots an absent vertex has the same encoding
as an inactive one. Neither can occur in the compressed forest. -/
structure Clean (s : Row b n m) : Prop where
  forest : Acyclic s.2.2.1 (fun _ => True)
  unused : ∀ i, s.1 i = false → s.2.1 i = false ∧ ∀ e,
    (s.2.2.1 e).1 ≠ .inl i ∧ (s.2.2.1 e).2 ≠ .inl i

theorem clean_key (s t : Row b n m) (h : label (decode s) = label (decode t))
    (hs : Clean s) : Clean t := by
  unfold label at h
  obtain ⟨f,g,eq⟩ := (key_eq _ _ _ _ _ _).mp h
  have same := (agrees_iff (decode s) (decode t) f g).mpr eq
  refine ⟨forest_agrees s t f g same hs.forest,?_⟩
  obtain ⟨ha,hd,hp,_,_⟩ := same
  intro i hi
  obtain ⟨d,p⟩ := hs.unused i ((ha i).trans hi)
  refine ⟨(hd i).symm.trans d,fun e => ?_⟩
  have no : (decode s).incidence (g e) (.inl i) = false := by
    simp [decode,(p (g e)).1,(p (g e)).2]
  have z : (decode t).incidence e (.inl i) = false :=
    (hp e (.inl i)).symm.trans no
  simpa [decode,not_or] using z

theorem clean_canonical (s : Row b n m) (h : Clean s) : Clean (canonical s) :=
  clean_key s _ (canonical_label s).symm h

namespace Introduce
open Finset

variable (s : Row b n m)

/-- The extra right-hand pin is the new vertex, not a forest edge.
There is no pin for any unused slot. -/
abbrev Domain := Pins s.1 (Option (Fin m))

def cells : Finset (Code (Domain s)) :=
  univ.filter fun c => indexRank c = c ∧ Respects s.1 (decode s) some c

theorem unique (r : Domain s → ℚ) (h : Respects s.1 (decode s) some r) :
    ∃! c ∈ cells s, ∀ i j, c i ≤ c j ↔ r i ≤ r j := by
  refine ⟨indexRank r,⟨?_,indexRank_le r⟩,?_⟩
  · refine mem_filter.mpr ⟨mem_univ _,index_congr _ _ (indexRank_le r),?_⟩
    intro i j
    exact (decide_eq_decide.mpr (indexRank_le r _ _)).trans (h i j)
  · rintro c ⟨hc,cmp⟩
    exact (mem_filter.mp hc).2.1.symm.trans (index_congr c r cmp)

variable (x : Fin b) (c : ↥(cells s))

def value : Token b m → ℕ
  | .inl i => if i = x then (c.val (.inr none)).val
              else if h : s.1 i = true then (c.val (.inl ⟨i,h⟩)).val else 0
  | .inr e => (c.val (.inr (some e))).val

def activate : Row b n m :=
  (fun i => decide (i = x) || s.1 i, s.2.1, s.2.2.1, s.2.2.2.1,
    indexRank (value s x c))

theorem read_activate :
    (decode (activate s x c)).read =
      pack (fun i => (decide (i = x) || s.1 i) = true) (fun i => s.2.1 i = true)
        s.2.2.1 (fun e => s.2.2.2.1 e = true) (value s x c) := by
  unfold activate
  rw [decode_read]
  exact pack_eq _ _ _ _ _ _ _ (fun _ => Or.inl rfl) (fun i j _ _ => indexRank_le _ i j)

theorem old_pin (free : s.1 x = false) (i : Pins s.1 (Fin m)) :
    value s x c (token s.1 i) = (c.val (expose s.1 some i)).val := by
  cases i with
  | inl i =>
    have ne : i.val ≠ x := fun h => Bool.noConfusion
      ((i.property.symm.trans (congrArg s.1 h)).trans free)
    simp [token,value,expose,ne,i.property]
  | inr e => rfl

/-- Each branch can use any rational representative of the old row.
Extend the prescribed images to hidden ranks as well. -/
theorem align (free : s.1 x = false) (r : Pins s.1 (Fin m) → ℚ)
    (hr : Records s.1 (decode s) r) :
    value s x c (.inl x) = (c.val (.inr none)).val ∧
    ∃ f : ℚ ↪o ℚ, ∀ i, f (r i) = (value s x c (token s.1 i) : ℚ) := by
  let z : Domain s → ℚ := fun i => (c.val i).val
  have fit : Respects s.1 (decode s) some z := by
    intro i j
    rw [← (mem_filter.mp c.property).2.2 i j]
    apply decide_eq_decide.mpr
    simp only [z,Nat.cast_le,Fin.le_def]
  obtain ⟨f,hf⟩ := align_pins s.1 (decode s) some r hr z fit
  refine ⟨by simp [value],f,fun i => ?_⟩
  rw [old_pin s x c free]
  exact hf i

theorem isolated (hs : Clean s) (free : s.1 x = false) :
    (activate s x c).1 x = true ∧ (activate s x c).2.1 x = false ∧
      ∀ e, ((activate s x c).2.2.1 e).1 ≠ .inl x ∧
        ((activate s x c).2.2.1 e).2 ≠ .inl x :=
  ⟨by simp [activate],hs.unused x free⟩

theorem clean (hs : Clean s) : Clean (activate s x c) := by
  refine ⟨hs.forest,?_⟩
  intro i hi
  simp [activate] at hi
  exact hs.unused i hi.2

end Introduce
end URMForestLift.Reduction.Summary.Bits

#print axioms URMForestLift.Reduction.Summary.Bits.clean_key
#print axioms URMForestLift.Reduction.Summary.Bits.clean_canonical
#print axioms URMForestLift.Reduction.Summary.Bits.Introduce.unique
#print axioms URMForestLift.Reduction.Summary.Bits.Introduce.read_activate
#print axioms URMForestLift.Reduction.Summary.Bits.Introduce.old_pin
#print axioms URMForestLift.Reduction.Summary.Bits.Introduce.align
#print axioms URMForestLift.Reduction.Summary.Bits.Introduce.isolated
#print axioms URMForestLift.Reduction.Summary.Bits.Introduce.clean
