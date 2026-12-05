module

public import K4D9R.Close
public import K4D9R.Comp

/-!
K4D9R.Glue2 — labelling two separated vertex sets as one block-diagonal labelling (native, Neon review pending).
`cat2 n1 eA eB` labels `{0..n1-1}` by `eA` and `{n1..}` by `eB`; `sig2` concatenates two relabellings. With `Sep2`
(disjoint, outside `U`, no `C`-edge between) the label edge count splits (`cat2_ec`) and two class isomorphisms give one
for `adjS n1 g1 g2` (`iso2`).
-/

@[expose] public section
namespace K4D9R
open SimpleGraph K4D9Q K4D9P.Cell43

variable {V : Type*} [Fintype V] [DecidableEq V]

def cat2 (n1 : Nat) (eA eB : Nat → V) : Nat → V := fun a => if a < n1 then eA a else eB (a - n1)

def sig2 (n1 : Nat) (σA σB : Nat → Nat) : Nat → Nat := fun a => if a < n1 then σA a else σB (a - n1) + n1

theorem cat2_lt {n1 : Nat} {eA eB : Nat → V} {a : Nat} (ha : a < n1) : cat2 n1 eA eB a = eA a := by
  simp [cat2, ha]

theorem cat2_ge {n1 : Nat} {eA eB : Nat → V} {a : Nat} (ha : n1 ≤ a) : cat2 n1 eA eB a = eB (a - n1) := by
  simp [cat2, show ¬ a < n1 by omega]

theorem sig2_bij {n1 n2 : Nat} {σA σB : Nat → Nat} (hA : Bij σA n1) (hB : Bij σB n2) : Bij (sig2 n1 σA σB) (n1 + n2) := by
  refine ⟨fun a ha => ?_, fun a ha b hb h => ?_⟩
  · unfold sig2; split
    · have := hA.1 a (by omega); omega
    · have := hB.1 (a - n1) (by omega); omega
  · unfold sig2 at h
    by_cases ha1 : a < n1 <;> by_cases hb1 : b < n1 <;> simp only [ha1, hb1, if_true, if_false] at h
    · exact hA.2 a ha1 b hb1 h
    · have := hA.1 a ha1; omega
    · have := hA.1 b hb1; omega
    · have := hB.2 (a - n1) (by omega) (b - n1) (by omega) (by omega); omega

section
variable (Cs : Finset (Sym2 V)) (U A B : Finset V) (C' : SimpleGraph V) [DecidableRel C'.Adj]
  (hadj : ∀ x y, C'.Adj x y ↔ s(x, y) ∈ Cs)
  {n1 n2 : Nat} {eA eB : Nat → V}

include hadj in
theorem cat2_cross (hsep : Sep2 Cs U A B) (eAin : ∀ a < n1, eA a ∈ A) (eBin : ∀ b < n2, eB b ∈ B) :
    ∀ a < n1, ∀ b, n1 ≤ b → b < n1 + n2 → hOf C' (cat2 n1 eA eB) a b = false := by
  intro a ha b hb hb'
  simp only [hOf, decide_eq_false_iff_not, cat2_lt ha, cat2_ge hb, hadj]
  exact hsep.2.2.2 _ (eAin a ha) _ (eBin _ (by omega))

theorem cat2_inj (hsep : Sep2 Cs U A B) (eAin : ∀ a < n1, eA a ∈ A) (eBin : ∀ b < n2, eB b ∈ B)
    (injA : ∀ a < n1, ∀ b < n1, eA a = eA b → a = b) (injB : ∀ a < n2, ∀ b < n2, eB a = eB b → a = b) :
    ∀ a < n1 + n2, ∀ b < n1 + n2, cat2 n1 eA eB a = cat2 n1 eA eB b → a = b := by
  intro a ha b hb h
  by_cases ha1 : a < n1 <;> by_cases hb1 : b < n1
  · rw [cat2_lt ha1, cat2_lt hb1] at h; exact injA a ha1 b hb1 h
  · rw [cat2_lt ha1, cat2_ge (by omega)] at h
    exact absurd h (hsep.2.2.1 _ (eAin a ha1) _ (eBin _ (by omega)))
  · rw [cat2_ge (by omega), cat2_lt hb1] at h
    exact absurd h.symm (hsep.2.2.1 _ (eAin b hb1) _ (eBin _ (by omega)))
  · rw [cat2_ge (by omega), cat2_ge (by omega)] at h
    have := injB _ (by omega) _ (by omega) h; omega

theorem cat2_notU (hsep : Sep2 Cs U A B) (eAin : ∀ a < n1, eA a ∈ A) (eBin : ∀ b < n2, eB b ∈ B) :
    ∀ a < n1 + n2, cat2 n1 eA eB a ∉ U := by
  intro a ha
  by_cases ha1 : a < n1
  · rw [cat2_lt ha1]; exact hsep.1 _ (eAin a ha1)
  · rw [cat2_ge (by omega)]; exact hsep.2.1 _ (eBin _ (by omega))

theorem cat2_cover (AeA : ∀ v ∈ A, ∃ a < n1, eA a = v) (BeB : ∀ v ∈ B, ∃ b < n2, eB b = v) :
    ∀ v ∈ A ∪ B, ∃ a < n1 + n2, cat2 n1 eA eB a = v := by
  intro v hv
  rcases Finset.mem_union.1 hv with hv | hv
  · obtain ⟨a, ha, rfl⟩ := AeA v hv; exact ⟨a, by omega, cat2_lt ha⟩
  · obtain ⟨b, hb, rfl⟩ := BeB v hv
    exact ⟨b + n1, by omega, by rw [cat2_ge (by omega)]; congr 1; omega⟩

include hadj in
theorem cat2_ec (hsep : Sep2 Cs U A B) (eAin : ∀ a < n1, eA a ∈ A) (eBin : ∀ b < n2, eB b ∈ B) :
    ec (hOf C' (cat2 n1 eA eB)) (n1 + n2) = ec (hOf C' eA) n1 + ec (hOf C' eB) n2 := by
  rw [ec_split _ n1 n2 (cat2_cross Cs U A B C' hadj hsep eAin eBin)]
  congr 1
  · exact ec_congr _ _ n1 fun a ha b hb => by simp [hOf, cat2_lt ha, cat2_lt hb]
  · exact ec_congr _ _ n2 fun a ha b hb => by
      simp only [hOf, cat2_ge (show n1 ≤ a + n1 by omega), cat2_ge (show n1 ≤ b + n1 by omega), Nat.add_sub_cancel]

include hadj in
theorem iso2 (hsep : Sep2 Cs U A B) (eAin : ∀ a < n1, eA a ∈ A) (eBin : ∀ b < n2, eB b ∈ B)
    {g1 g2 : List Nat} {σA σB : Nat → Nat} (hσA : Bij σA n1) (hσB : Bij σB n2)
    (hA : ∀ a < n1, ∀ b < n1, adjR g1 a b = hOf C' eA (σA a) (σA b))
    (hB : ∀ a < n2, ∀ b < n2, adjR g2 a b = hOf C' eB (σB a) (σB b)) :
    ∀ a < n1 + n2, ∀ b < n1 + n2,
      adjS n1 g1 g2 a b = hOf C' (cat2 n1 eA eB) (sig2 n1 σA σB a) (sig2 n1 σA σB b) := by
  intro a ha b hb
  by_cases ha1 : a < n1 <;> by_cases hb1 : b < n1
  · have h1 := hσA.1 a ha1; have h2 := hσA.1 b hb1
    simp only [adjS, sig2, ha1, hb1, and_self, if_true, hOf, cat2_lt h1, cat2_lt h2]
    rw [hA a ha1 b hb1]; rfl
  · have h1 := hσA.1 a ha1; have h2 := hσB.1 (b - n1) (by omega)
    simp only [adjS, sig2, ha1, hb1, if_true, if_false, false_and, and_false]
    rw [if_neg (by omega)]
    symm
    simp only [hOf, decide_eq_false_iff_not, cat2_lt h1, cat2_ge (show n1 ≤ σB (b - n1) + n1 by omega),
      Nat.add_sub_cancel, hadj]
    exact hsep.2.2.2 _ (eAin _ h1) _ (eBin _ h2)
  · have h1 := hσB.1 (a - n1) (by omega); have h2 := hσA.1 b hb1
    simp only [adjS, sig2, ha1, hb1, if_true, if_false, false_and, and_false]
    rw [if_neg (by omega)]
    symm
    simp only [hOf, decide_eq_false_iff_not, cat2_lt h2, cat2_ge (show n1 ≤ σB (a - n1) + n1 by omega),
      Nat.add_sub_cancel, hadj]
    rw [Sym2.eq_swap]
    exact hsep.2.2.2 _ (eAin _ h2) _ (eBin _ h1)
  · have h1 := hσB.1 (a - n1) (by omega); have h2 := hσB.1 (b - n1) (by omega)
    simp only [adjS, sig2, ha1, hb1, if_false, false_and]
    rw [if_pos (by omega)]
    simp only [hOf, cat2_ge (show n1 ≤ σB (a - n1) + n1 by omega), cat2_ge (show n1 ≤ σB (b - n1) + n1 by omega),
      Nat.add_sub_cancel]
    rw [hB _ (by omega) _ (by omega)]; rfl

end
theorem Sep2.symm {Cs : Finset (Sym2 V)} {U A B : Finset V} (h : Sep2 Cs U A B) : Sep2 Cs U B A :=
  ⟨h.2.1, h.1, fun b hb a ha hab => h.2.2.1 a ha b hb hab.symm,
    fun b hb a ha hC => h.2.2.2 a ha b hb (by rw [Sym2.eq_swap]; exact hC)⟩

theorem Sep2.union {Cs : Finset (Sym2 V)} {U A B B' : Finset V} (h1 : Sep2 Cs U A B) (h2 : Sep2 Cs U A B') :
    Sep2 Cs U A (B ∪ B') := by
  refine ⟨h1.1, fun b hb => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_⟩
  · rcases Finset.mem_union.1 hb with hb | hb
    · exact h1.2.1 b hb
    · exact h2.2.1 b hb
  · rcases Finset.mem_union.1 hb with hb | hb
    · exact h1.2.2.1 a ha b hb
    · exact h2.2.2.1 a ha b hb
  · rcases Finset.mem_union.1 hb with hb | hb
    · exact h1.2.2.2 a ha b hb
    · exact h2.2.2.2 a ha b hb

theorem cat2_mem {A B : Finset V} {n1 n2 : Nat} {eA eB : Nat → V} (eAin : ∀ a < n1, eA a ∈ A)
    (eBin : ∀ b < n2, eB b ∈ B) : ∀ a < n1 + n2, cat2 n1 eA eB a ∈ A ∪ B := by
  intro a ha
  by_cases ha1 : a < n1
  · rw [cat2_lt ha1]; exact Finset.mem_union_left _ (eAin a ha1)
  · rw [cat2_ge (by omega)]; exact Finset.mem_union_right _ (eBin _ (by omega))

end K4D9R
end
