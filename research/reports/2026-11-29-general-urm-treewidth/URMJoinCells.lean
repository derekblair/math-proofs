import URMCells
import URMPins

namespace URMForestLift.Reduction.Summary.Bits

variable {B A C E F I : Type}

/-- Only active bag labels contribute pins. Two children use the same
bag summand and disjoint occurrence summands, even for parallel edges. -/
abbrev Pins (a : B → Bool) (E : Type) := {x : B // a x = true} ⊕ E

def token (a : B → Bool) : Pins a E → B ⊕ E := Sum.map Subtype.val id

def expose (a : B → Bool) (j : E → I) : Pins a E → Pins a I := Sum.map id j

abbrev Compatible (a : B → Bool) (s : Bits B A E) (t : Bits B C F) :=
  ∀ x, s.active x = a x ∧ t.active x = a x ∧
    (s.covered x = true → t.covered x = false)

def unionCover (s : Bits B A E) (t : Bits B C F) (x : B) :=
  s.covered x || t.covered x

abbrev Respects (a : B → Bool) (s : Bits B A E) (j : E → I)
    {R : Type} [LinearOrder R] (r : Pins a I → R) :=
  ∀ x y : Pins a E, decide (r (expose a j x) ≤ r (expose a j y)) =
    s.le (token a x) (token a y)

/-- This reads only the live part of a child's comparison table. -/
def Records (a : B → Bool) (s : Bits B A E) (r : Pins a E → ℚ) :=
  ∀ x y, s.le (token a x) (token a y) = true ↔ r x ≤ r y

theorem records_pack (a : B → Bool) (s : Bits B A E) (d : B → Prop)
    (p : E → (B ⊕ A) × (B ⊕ A)) (u : E → Prop) (r : B ⊕ E → ℚ)
    (h : s.read = pack (fun x => a x = true) d p u r) :
    Records a s (r ∘ token a) := by
  have livePin (x : Pins a E) : visible (fun i => a i = true) (token a x) := by
    cases x with
    | inl i => exact i.property
    | inr i => trivial
  intro x y
  change s.read.le (token a x) (token a y) ↔ r (token a x) ≤ r (token a y)
  rw [h]
  exact ⟨fun e => e.2.2,fun e => ⟨livePin x,livePin y,e⟩⟩

variable [Fintype B] [Fintype E] [Fintype F]
    [DecidableEq B] [DecidableEq E] [DecidableEq F]

def joinCells (a : B → Bool) (s : Bits B A E) (t : Bits B C F) :
    Finset (Code (Pins a (E ⊕ F))) :=
  Finset.univ.filter fun c =>
    Compatible a s t ∧ indexRank c = c ∧
      Respects a s Sum.inl c ∧ Respects a t Sum.inr c

/-- Unpack the filter with the same abstract instances used to form it. -/
theorem joinCells_spec (a : B → Bool) (s : Bits B A E) (t : Bits B C F)
    {c : Code (Pins a (E ⊕ F))} (hc : c ∈ joinCells a s t) :
    Compatible a s t ∧ indexRank c = c ∧
      Respects a s Sum.inl c ∧ Respects a t Sum.inr c :=
  (Finset.mem_filter.mp hc).2

theorem join_unique (a : B → Bool) (s : Bits B A E) (t : Bits B C F)
    (r : Pins a (E ⊕ F) → ℚ) (ok : Compatible a s t)
    (l : Respects a s Sum.inl r) (k : Respects a t Sum.inr r) :
    ∃! c ∈ joinCells a s t, ∀ i j, c i ≤ c j ↔ r i ≤ r j := by
  refine ⟨indexRank r,⟨?_,indexRank_le r⟩,?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok,
      index_congr _ _ (indexRank_le r),?_,?_⟩
    · intro x y
      exact (decide_eq_decide.mpr (indexRank_le r _ _)).trans (l x y)
    · intro x y
      exact (decide_eq_decide.mpr (indexRank_le r _ _)).trans (k x y)
  · rintro c ⟨hc,cmp⟩
    exact (Finset.mem_filter.mp hc).2.2.1.symm.trans (index_congr c r cmp)

omit [DecidableEq B] [DecidableEq E] in
theorem align_pins (a : B → Bool) (s : Bits B A E) (j : E → I)
    (r : Pins a E → ℚ) (h : Records a s r) (z : Pins a I → ℚ)
    (fit : Respects a s j z) :
    ∃ f : ℚ ↪o ℚ, ∀ i, f (r i) = z (expose a j i) := by
  apply Piece.align r (z ∘ expose a j)
  intro x y
  change r x ≤ r y ↔ z (expose a j x) ≤ z (expose a j y)
  rw [← h x y, ← fit x y, decide_eq_true_eq]

/-- Every enumerated join works for any pair of rational representatives
of the child tables. The embeddings are total, including on hidden ranks. -/
theorem join_align (a : B → Bool) (s : Bits B A E) (t : Bits B C F)
    (r : Pins a E → ℚ) (u : Pins a F → ℚ) (l : Records a s r) (k : Records a t u)
    {c : Code (Pins a (E ⊕ F))} (hc : c ∈ joinCells a s t) :
    Compatible a s t ∧ ∃ (f g : ℚ ↪o ℚ),
      (∀ i, f (r i) = ((c (expose a Sum.inl i)).val : ℚ)) ∧
      (∀ i, g (u i) = ((c (expose a Sum.inr i)).val : ℚ)) := by
  obtain ⟨ok,_,left,right⟩ := joinCells_spec a s t hc
  let z : Pins a (E ⊕ F) → ℚ := fun i => (c i).val
  have cmp (i j) : decide (z i ≤ z j) = decide (c i ≤ c j) := by
    apply decide_eq_decide.mpr
    simp only [z,Nat.cast_le,Fin.le_def]
  obtain ⟨f,hf⟩ := align_pins a s Sum.inl r l z
    (fun i j => (cmp _ _).trans (left i j))
  obtain ⟨g,hg⟩ := align_pins a t Sum.inr u k z
    (fun i j => (cmp _ _).trans (right i j))
  exact ⟨ok,f,g,hf,hg⟩

end URMForestLift.Reduction.Summary.Bits
#print axioms URMForestLift.Reduction.Summary.Bits.records_pack
#print axioms URMForestLift.Reduction.Summary.Bits.joinCells_spec
#print axioms URMForestLift.Reduction.Summary.Bits.join_unique
#print axioms URMForestLift.Reduction.Summary.Bits.align_pins
#print axioms URMForestLift.Reduction.Summary.Bits.join_align
