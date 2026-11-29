import Mathlib

namespace URMForest

open Relation

/-- The sparse stored edge from a positive index to its earlier parent,
retained at a given connectivity threshold. -/
def Step (m : Nat → Nat → Nat) (p : Nat → Nat) (w a b : Nat) : Prop :=
  (0 < a ∧ p a = b ∨ 0 < b ∧ p b = a) ∧ w ≤ m a b

theorem existsParents (m : Nat → Nat → Nat) :
    ∃ p : Nat → Nat, ∀ i, 0 < i →
      p i < i ∧ ∀ j, j < i → m i j ≤ m i (p i) := by
  classical
  have hp (i : Nat) (hi : 0 < i) : ∃ j, j < i ∧ ∀ k, k < i → m i k ≤ m i j := by
    let V := (Finset.range i).image (m i)
    have hV : V.Nonempty := ⟨m i 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hi, rfl⟩⟩
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (Finset.max'_mem V hV)
    refine ⟨j, Finset.mem_range.mp hj, fun k hk => ?_⟩
    rw [he]
    exact Finset.le_max' V _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
  exact ⟨fun i => if hi : 0 < i then Classical.choose (hp i hi) else 0,
    fun i hi => by simpa [hi] using Classical.choose_spec (hp i hi)⟩

theorem closureIff (m : Nat → Nat → Nat) (symm : ∀ i j, m i j = m j i)
    (trans : ∀ i j k w, w ≤ m i j → w ≤ m j k → w ≤ m i k)
    (p : Nat → Nat)
    (hp : ∀ i, 0 < i → p i < i ∧ ∀ j, j < i → m i j ≤ m i (p i))
    (w n a b : Nat) (han : a < n) (hbn : b < n) :
    ReflTransGen (fun x y => x < n ∧ y < n ∧ Step m p w x y) a b ↔ a = b ∨ w ≤ m a b := by
  let R := fun x y => x < n ∧ y < n ∧ Step m p w x y
  change ReflTransGen R a b ↔ _
  have hs {a b : Nat} (h : R a b) : R b a :=
    ⟨h.2.1, h.1, h.2.2.1.symm, (symm a b) ▸ h.2.2.2⟩
  have reverse {a b : Nat} (h : ReflTransGen R a b) :
      ReflTransGen R b a := by
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact (ReflTransGen.single (hs hstep)).trans ih
  have build (i : Nat) : i < n → ∀ j, j < i → w ≤ m i j → ReflTransGen R i j := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hin j hj hw
      have hi : 0 < i := Nat.zero_le j |>.trans_lt hj
      obtain ⟨hpi, hmax⟩ := hp i hi
      have hwp : w ≤ m i (p i) := hw.trans (hmax j hj)
      have first : ReflTransGen R i (p i) := .single ⟨hin, hpi.trans hin, Or.inl ⟨hi, rfl⟩, hwp⟩
      have hop : w ≤ m (p i) j := trans _ _ _ _ ((symm i (p i)) ▸ hwp) hw
      rcases lt_trichotomy (p i) j with h | h | h
      · apply first.trans
        apply reverse
        apply ih j hj (hj.trans hin) (p i) h
        rwa [symm j (p i)]
      · exact h ▸ first
      · exact first.trans (ih (p i) hpi (hpi.trans hin) j h hop)
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      rcases ih hstep.1 with h | h
      · exact Or.inr (h ▸ hstep.2.2.2)
      · exact Or.inr (trans _ _ _ _ h hstep.2.2.2)
  · rintro (rfl | h)
    · exact .refl
    · rcases lt_trichotomy a b with hab | hab | hab
      · exact reverse (build b hbn a hab ((symm a b) ▸ h))
      · exact hab ▸ ReflTransGen.refl
      · exact build a han b hab h

#print axioms existsParents
#print axioms closureIff
end URMForest
