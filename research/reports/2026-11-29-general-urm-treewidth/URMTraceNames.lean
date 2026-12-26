import URMVertexLift

namespace URMForestLift.Reduction

variable {A : Type}

/-- Reinsert names in reverse deletion order, one fresh slot per deletion. -/
def Slots (B : Type) : List A → Type
  | [] => B
  | _ :: xs => Option (Slots B xs)

def readSlot (p : A → Prop) : (xs : List A) → Slots (Subtype p) xs → A
  | [], z => z.val
  | x :: xs, z => Option.elim z x (readSlot p xs)

def carrySlot (p : A → Prop) : (xs : List A) → Subtype p → Slots (Subtype p) xs
  | [], z => z
  | _ :: xs, z => some (carrySlot p xs z)

theorem read_carry (p : A → Prop) (xs : List A) (z : Subtype p) :
    readSlot p xs (carrySlot p xs z) = z.val := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

/-- Deletions as a relation on active names, independent of incidence. -/
inductive Peels : (A → Prop) → List A → (A → Prop) → Prop
  | done (p) : Peels p [] p
  | drop {p q r : A → Prop} {x xs} (hx : p x)
      (eq : ∀ z, q z ↔ p z ∧ z ≠ x) (tail : Peels q xs r) : Peels p (x :: xs) r

theorem Peels.spec {p r : A → Prop} {xs : List A} (h : Peels p xs r) :
    Function.Injective (readSlot r xs) ∧
      ∀ a, p a ↔ ∃ z, readSlot r xs z = a := by
  induction h with
  | done p =>
    exact ⟨fun _ _ e => Subtype.ext e, fun a =>
      ⟨fun ha => ⟨⟨a,ha⟩,rfl⟩, by rintro ⟨z,rfl⟩; exact z.property⟩⟩
  | @drop p q r x xs hx eq tail ih =>
    have away (z : Slots (Subtype r) xs) : readSlot r xs z ≠ x :=
      ((eq _).mp ((ih.2 _).mpr ⟨z,rfl⟩)).2
    constructor
    · change Function.Injective (readSlot r (x :: xs) : Option (Slots (Subtype r) xs) → A)
      rintro (_|u) (_|v) e
      · rfl
      · exact (away v e.symm).elim
      · exact (away u e).elim
      · exact congrArg some (ih.1 e)
    · intro a
      change p a ↔ ∃ z : Option (Slots (Subtype r) xs), readSlot r (x :: xs) z = a
      constructor
      · intro ha
        by_cases e : a = x
        · exact ⟨none,e.symm⟩
        obtain ⟨z,hz⟩ := (ih.2 a).mp ((eq a).mpr ⟨ha,e⟩)
        exact ⟨some z,hz⟩
      · rintro ⟨(_|z),e⟩
        · exact (show x = a from e) ▸ hx
        · exact ((eq a).mp ((ih.2 a).mpr ⟨z,e⟩)).1

variable {E F V W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]
    {g r : Tree E V} {b : Finset V} {w : E → W} {l : List (V × Option E)}

/-- Keep every ambient name outside the initial tree available to the exterior. -/
def names (initial t : Tree E V) (z : V) := z ∈ t.vertices ∨ z ∉ initial.vertices

theorem Trace.vertexPeels (tr : Trace w b g l r) (initial : Tree E V)
    (sub : g.vertices ⊆ initial.vertices) :
    Peels (names initial g) (l.map Prod.fst) (names initial r) := by
  induction tr with
  | stop => exact .done _
  | @alone t x l r hc hx h tail ih =>
    have mem := (Finset.mem_sdiff.mp (Finset.mem_filter.mp
      (show x ∈ candidates t b from hx.symm ▸ Finset.min'_mem _ hc)).1).1
    have hinit := sub mem
    refine .drop (.inl mem) ?_ (ih ((Finset.erase_subset x t.vertices).trans sub))
    intro z
    simp only [names,isolate,Finset.mem_erase]
    grind
  | @step t x y i l r hc hx h pick hi ends tail ih =>
    have mem := (Finset.mem_sdiff.mp (Finset.mem_filter.mp
      (show x ∈ candidates t b from hx.symm ▸ Finset.min'_mem _ hc)).1).1
    have hinit := sub mem
    refine .drop (.inl mem) ?_ (ih ((Finset.erase_subset x t.vertices).trans sub))
    intro z
    simp only [names,contract,Finset.mem_erase]
    grind

theorem Trace.vertexBijection (tr : Trace w b g l r) :
    Function.Bijective (readSlot (names g r) (l.map Prod.fst)) := by
  have h := (tr.vertexPeels g (Finset.Subset.refl _)).spec
  exact ⟨h.1,fun a => (h.2 a).mp (Classical.em _)⟩

theorem Trace.edgePeels (tr : Trace w b g l r) :
    Peels (active g : E ⊕ F → Prop)
      ((l.filterMap Prod.snd).map Sum.inl) (active r) := by
  induction tr with
  | stop => exact .done _
  | alone _ _ _ _ ih => exact ih
  | @step t x y i l r hc hx h pick hi ends tail ih =>
    refine .drop (x := Sum.inl i) hi ?_ ih
    rintro (j|f) <;> simp [active,contract,and_comm]

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.read_carry
#print axioms URMForestLift.Reduction.Peels.spec
#print axioms URMForestLift.Reduction.Trace.vertexPeels
#print axioms URMForestLift.Reduction.Trace.vertexBijection
#print axioms URMForestLift.Reduction.Trace.edgePeels

namespace URMForestLift.Reduction

variable {A : Type} {p r : A → Prop} {xs : List A}

/-- A final name occurs only at its carried slot. All other slots are restored. -/
theorem Peels.retention (h : Peels p xs r) (s : A → Prop)
    (z : Slots (Subtype r) xs) :
    (s (readSlot r xs z) ∨ p (readSlot r xs z) ∧ ¬ r (readSlot r xs z)) ↔
      ∀ a : Subtype r, z = carrySlot r xs a → s a.val := by
  constructor
  · rintro hs a rfl
    rw [read_carry] at hs
    exact hs.resolve_right (fun bad => bad.2 a.property)
  · intro hs
    by_cases hr : r (readSlot r xs z)
    · exact .inl (hs ⟨_,hr⟩ (h.spec.1 (read_carry r xs ⟨_,hr⟩).symm))
    · exact .inr ⟨(h.spec.2 _).mpr ⟨z,rfl⟩,hr⟩

variable {E F V W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]
    {g r : Tree E V} {b : Finset V} {w : E → W} {l : List (V × Option E)}

theorem Trace.exteriorNames (tr : Trace w b g l r) {q : F → V × V}
    (out : Exterior g b q) (f : F) :
    names g r (q f).1 ∧ names g r (q f).2 := by
  have keep : ∀ z ∈ g.vertices, z ∈ b → z ∈ r.vertices := by
    clear out
    induction tr with
    | stop => exact fun _ hz _ => hz
    | @alone t x l r hc hx h tail ih =>
      have nb := (Finset.mem_sdiff.mp (Finset.mem_filter.mp
        (show x ∈ candidates t b from hx.symm ▸ Finset.min'_mem _ hc)).1).2
      exact fun z hz hb => ih z (Finset.mem_erase.mpr ⟨by grind,hz⟩) hb
    | @step t x y i l r hc hx h pick hi ends tail ih =>
      have nb := (Finset.mem_sdiff.mp (Finset.mem_filter.mp
        (show x ∈ candidates t b from hx.symm ▸ Finset.min'_mem _ hc)).1).2
      exact fun z hz hb => ih z (Finset.mem_erase.mpr ⟨by grind,hz⟩) hb
  have ok (z : V) (hz : (q f).1 = z ∨ (q f).2 = z) : names g r z := by
    by_cases mem : z ∈ g.vertices
    · exact .inl (keep z mem (by
        by_contra nb
        exact not_or.mpr (out z mem nb f) hz))
    · exact .inr mem
  exact ⟨ok _ (.inl rfl),ok _ (.inr rfl)⟩

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.Peels.retention
#print axioms URMForestLift.Reduction.Trace.exteriorNames
