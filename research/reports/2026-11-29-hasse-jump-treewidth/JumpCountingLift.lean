import Mathlib

namespace JumpCountingLift

variable {V : Type*}

abbrev Node (V : Type*) := V × Fin 3

def Adjacent (pos : Node V → ℕ) (a b : Node V) : Prop :=
  pos a+1 = pos b

def LiftRel (P : V → V → Prop) (a b : Node V) : Prop :=
  (a.1=b.1 ∧ a.2 < b.2) ∨ (P a.1 b.1 ∧ a.2=0 ∧ b.2=2)

def Packed (pos : Node V → ℕ) : Prop :=
  ∀ v, Adjacent pos (v,0) (v,1) ∧ Adjacent pos (v,1) (v,2)

theorem adjacentLeftUnique (pos : Node V → ℕ) (inj : Function.Injective pos)
    {a b c : Node V} (ha : Adjacent pos a c) (hb : Adjacent pos b c) : a=b := by
  apply inj
  unfold Adjacent at *
  omega

theorem fromOne {P : V → V → Prop} {x : V} {b : Node V}
    (h : LiftRel P (x,1) b) : b = (x,2) := by
  rcases b with ⟨v,j⟩
  rcases h with ⟨hv,hj⟩ | ⟨_,hn,_⟩
  · change x = v at hv
    subst v
    have hlt : 1 < j.val := hj
    have hh : j = (2 : Fin 3) := Fin.ext (by have := j.isLt; omega)
    rw [hh]
  · simp at hn

theorem fromZero {P : V → V → Prop} {x : V} {b : Node V}
    (h : LiftRel P (x,0) b) : b = (x,1) ∨ ∃ y, b=(y,2) := by
  rcases b with ⟨v,j⟩
  rcases h with ⟨hv,hj⟩ | ⟨_,_,hj⟩
  · change x = v at hv
    subst v
    have hlt : 0 < j.val := hj
    have jj : j.val = 1 ∨ j.val = 2 := by have := j.isLt; omega
    rcases jj with hh | hh
    · exact Or.inl (by rw [show j = (1 : Fin 3) from Fin.ext hh])
    · exact Or.inr ⟨x,by rw [show j = (2 : Fin 3) from Fin.ext hh]⟩
  · exact Or.inr ⟨v, by simpa using hj⟩

theorem eligibleOfLift {P : V → V → Prop} {a b : Node V} (h : LiftRel P a b) :
    a.2=0 ∨ a.2=1 := by
  rcases h with ⟨_,hstage⟩ | ⟨_,hstage,_⟩
  · have hb := b.2.isLt
    have ha : a.2.val < b.2.val := hstage
    have he : a.2.val = 0 ∨ a.2.val = 1 := by omega
    exact he.elim (fun e => Or.inl (Fin.ext e)) (fun e => Or.inr (Fin.ext e))
  · exact Or.inl hstage

section Count
variable [Fintype V]

/-- Each position can start at most one consecutive bump, so this is the
ordinary bump count for distinct positions. -/
noncomputable def bumpSources (P : V → V → Prop) (pos : Node V → ℕ) : Finset (Node V) := by
  classical
  exact Finset.univ.filter (fun a => ∃ b, Adjacent pos a b ∧ LiftRel P a b)

def eligible : Finset (Node V) :=
  Finset.univ.product ({0,1} : Finset (Fin 3))

theorem eligibleCard : (eligible (V := V)).card = 2 * Fintype.card V := by
  simp [eligible, Finset.card_product, mul_comm]

theorem bumpsSubset (P : V → V → Prop) (pos : Node V → ℕ) :
    bumpSources P pos ⊆ eligible := by
  classical
  intro a ha
  obtain ⟨b,_,hl⟩ := (Finset.mem_filter.mp ha).2
  obtain hh | hh := eligibleOfLift hl <;> simp [eligible, hh]

theorem bumpBound (P : V → V → Prop) (pos : Node V → ℕ) :
    (bumpSources P pos).card ≤ 2*Fintype.card V := by
  rw [← eligibleCard]
  exact Finset.card_le_card (bumpsSubset P pos)

/-- Equality forces all private 0→1 and 1→2 pairs to be adjacent. In
particular, it excludes every cross 0→2 bump. -/
theorem packedOfMax (P : V → V → Prop) (pos : Node V → ℕ)
    (inj : Function.Injective pos)
    (he : (bumpSources P pos).card = 2 * Fintype.card V) :
    Packed pos := by
  classical
  have heq : bumpSources P pos = eligible :=
    Finset.eq_of_subset_of_card_le (bumpsSubset P pos) (by rw [eligibleCard, he])
  have get (v : V) (i : Fin 3) (hi : i=0 ∨ i=1) :
      ∃ b, Adjacent pos (v,i) b ∧ LiftRel P (v,i) b := by
    apply (Finset.mem_filter.mp (show (v,i) ∈ bumpSources P pos from ?_)).2
    rw [heq]
    rcases hi with rfl | rfl <;> simp [eligible]
  have sec (v : V) : Adjacent pos (v,1) (v,2) := by
    obtain ⟨b,hb,hr⟩ := get v 1 (Or.inr rfl)
    rwa [fromOne hr] at hb
  intro v
  refine ⟨?_,sec v⟩
  obtain ⟨b,hb,hr⟩ := get v 0 (Or.inl rfl)
  rcases fromZero hr with hh | ⟨y,hy⟩
  · rwa [hh] at hb
  · rw [hy] at hb
    have hexy := adjacentLeftUnique pos inj hb (sec y)
    have hfin := congrArg Prod.snd hexy
    simp at hfin

theorem maxOfPacked (P : V → V → Prop) (pos : Node V → ℕ)
    (h : Packed pos) : (bumpSources P pos).card = 2 * Fintype.card V := by
  classical
  have eq : bumpSources P pos = eligible := by
    apply Finset.Subset.antisymm (bumpsSubset P pos)
    intro a ha
    rcases a with ⟨v,i⟩
    have hi : i=0 ∨ i=1 := by simpa [eligible] using ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hi with rfl | rfl
    · exact ⟨(v,1), (h v).1, Or.inl ⟨rfl,by change (0 : Fin 3) < 1; decide⟩⟩
    · exact ⟨(v,2), (h v).2, Or.inl ⟨rfl,by change (1 : Fin 3) < 2; decide⟩⟩
  rw [eq, eligibleCard]

end Count

/-- For packed triples with distinct positions, any lifted cross
comparison enforces the original order on block starts. -/
theorem crossReadsOriginal (pos : Node V → ℕ) (inj : Function.Injective pos)
    (pack : Packed pos) {x y : V} (hne : x ≠ y)
    (h : pos (x,0) < pos (y,2)) : pos (x,0) < pos (y,0) := by
  have hy₁ := (pack y).1
  have hy₂ := (pack y).2
  unfold Adjacent at hy₁ hy₂
  have hneq (i : Fin 3) : pos (x,0) ≠ pos (y,i) :=
    fun e => hne (congrArg Prod.fst (inj e))
  have h₀ := hneq 0
  have h₁ := hneq 1
  have h₂ := hneq 2
  omega

theorem noCrossBump (pos : Node V → ℕ) (inj : Function.Injective pos) (pack : Packed pos)
    (x y : V) : ¬ Adjacent pos (x,0) (y,2) := by
  intro h
  have he := adjacentLeftUnique pos inj h (pack y).2
  have hfin := congrArg Prod.snd he
  simp at hfin

theorem packedPos (pos : Node V → ℕ) (pack : Packed pos) (v : V) (i : Fin 3) :
    pos (v,i) = pos (v,0) + i.val := by
  have h₁ := (pack v).1
  have h₂ := (pack v).2
  unfold Adjacent at h₁ h₂
  fin_cases i <;> simp_all <;> omega

theorem packedOrderIff (P : V → V → Prop) (irr : ∀ x, ¬ P x x)
    (pos : Node V → ℕ) (inj : Function.Injective pos) (pack : Packed pos) :
    (∀ a b, LiftRel P a b → pos a < pos b) ↔
      (∀ x y, P x y → pos (x,0) < pos (y,0)) := by
  constructor
  · intro h x y hxy
    have hne : x ≠ y := by intro he; subst y; exact irr x hxy
    exact crossReadsOriginal pos inj pack hne (h _ _ (Or.inr ⟨hxy,rfl,rfl⟩))
  · intro h a b hab
    rcases a with ⟨x,i⟩
    rcases b with ⟨y,j⟩
    rcases hab with ⟨he,hlt⟩ | ⟨hxy,hi,hj⟩
    · change x=y at he
      subst y
      have hh : i.val<j.val := hlt
      rw [packedPos pos pack x i, packedPos pos pack x j]
      omega
    · change i=0 at hi
      change j=2 at hj
      subst i
      subst j
      have hh := h x y hxy
      rw [packedPos pos pack y 2]
      omega

end JumpCountingLift

#print axioms JumpCountingLift.bumpBound
#print axioms JumpCountingLift.packedOfMax
#print axioms JumpCountingLift.maxOfPacked
#print axioms JumpCountingLift.crossReadsOriginal

#print axioms JumpCountingLift.noCrossBump
#print axioms JumpCountingLift.packedOrderIff
