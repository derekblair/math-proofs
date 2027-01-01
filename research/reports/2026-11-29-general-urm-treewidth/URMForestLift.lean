import URMThresholdCompression

namespace URMForestLift
open Relation URMThresholdCompression

variable {E V W : Type*} [LinearOrder W]

/-- Edge identities distinguish parallel occurrences at a join. -/
def Step (p : E → V × V) (s : E → Prop) (x y : V) : Prop :=
  ∃ e, s e ∧ ((x = (p e).1 ∧ y = (p e).2) ∨ (x = (p e).2 ∧ y = (p e).1))

abbrev Path (p : E → V × V) (s : E → Prop) := ReflTransGen (Step p s)

theorem reversePath {p : E → V × V} {s : E → Prop} : SymmetricRel (Path p s) :=
  closureSymmetric (by
    rintro x y ⟨e,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨e,h,.inr ⟨rfl,rfl⟩⟩
    · exact ⟨e,h,.inl ⟨rfl,rfl⟩⟩)

theorem direct {p : E → V × V} {s : E → Prop} (e : E) (h : s e) :
    Path p s (p e).1 (p e).2 := .single ⟨e,h,.inl ⟨rfl,rfl⟩⟩

theorem transport {F U : Type*} {p : E → V × V} {s : E → Prop}
    {q : F → U × U} {r : F → Prop} (f : V → U)
    (edge : ∀ e, s e → Path q r (f (p e).1) (f (p e).2)) {x y}
    (h : Path p s x y) : Path q r (f x) (f y) := by
  apply liftOldPath f _ h
  rintro a b ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact edge e he
  · exact reversePath (edge e he)

/-- Every retained occurrence is a bridge. Every input edge is spanned
at its own score, including edges omitted by tie breaking. -/
structure Greedy (p : E → V × V) (w : E → W) (s : E → Prop) : Prop where
  bridge : ∀ i, s i → ¬ Path p (fun e => s e ∧ e ≠ i) (p i).1 (p i).2
  span : ∀ i, Path p (fun e => s e ∧ w i ≤ w e) (p i).1 (p i).2

theorem Greedy.threshold {p : E → V × V} {w : E → W} {s : E → Prop}
    (g : Greedy p w s) (t : W) (x y : V) :
    Path p (fun e => s e ∧ t ≤ w e) x y ↔ Path p (fun e => t ≤ w e) x y := by
  constructor
  · exact transport id (fun e h => direct e h.2)
  · apply transport id
    intro i hi
    exact transport id (fun e h => direct e ⟨h.1, hi.trans h.2⟩) (g.span i)

variable [DecidableEq E] (p : E → V × V) (i : E)

/-- Orient the segment with its weaker half first. The new occurrence
is the strong half. It survives even if the segment is opened. -/
def splitEdge : Option E → Option V × Option V
  | none => (none, some (p i).2)
  | some e => (some (p e).1, if e = i then none else some (p e).2)

def extend (s : E → Prop) : Option E → Prop
  | none => True
  | some e => s e

def score (w : E → W) (b : W) : Option E → W
  | none => b
  | some e => w e

theorem contract {s : E → Prop} {r : Option E → Prop}
    (hs : ∀ e, r (some e) → s e) {x y}
    (h : Path (splitEdge p i) r x y) :
    Path p s (x.getD (p i).2) (y.getD (p i).2) := by
  apply transport (fun z => z.getD (p i).2) _ h
  rintro (_|e) he
  · exact .refl
  · by_cases hi : e = i
    · subst e
      simpa [splitEdge] using direct (p := p) (s := s) i (hs i he)
    · simpa [splitEdge,hi] using direct (p := p) (s := s) e (hs e he)

theorem expand {s : E → Prop} {r : Option E → Prop}
    (hs : ∀ e, s e → r (some e)) (hb : s i → r none) {x y}
    (h : Path p s x y) :
    Path (splitEdge p i) r (some x) (some y) := by
  apply transport some _ h
  intro e he
  have a := direct (p := splitEdge p i) (s := r) (some e) (hs e he)
  by_cases hi : e = i
  · subst e
    simp only [splitEdge] at a
    exact a.trans (direct (p := splitEdge p i) (s := r) none (hb he))
  · simpa [splitEdge,hi] using a

theorem splitGreedy {w : E → W} {s : E → Prop} (g : Greedy p w s)
    {b : W} (hb : w i ≤ b) :
    Greedy (splitEdge p i) (score w b) (extend s) := by
  constructor
  · rintro (_|j) hj h
    · by_cases hi : s i
      · apply g.bridge i hi
        apply transport (fun z => z.getD (p i).1) _ h
        rintro (_|e) he
        · exact (he.2 rfl).elim
        · by_cases eq : e = i
          · subst e
            simp only [splitEdge]
            exact .refl
          · simp only [splitEdge, ite_eq_right eq]
            exact direct e ⟨he.1,eq⟩
      · rcases h.cases_head with eq | ⟨z,⟨_|e,he,ends⟩,_⟩
        · cases eq
        · exact he.2 rfl
        · have ne : e ≠ i := fun eq => hi (eq ▸ (show s e from he.1))
          simp [splitEdge,ne] at ends
    · apply g.bridge j hj
      have a := contract p i (s := fun e => s e ∧ e ≠ j)
        (fun e he => ⟨he.1,fun eq => he.2 (congrArg some eq)⟩) h
      by_cases eq : j = i
      · subst j; simpa [splitEdge] using a
      · simpa [splitEdge,eq] using a
  · rintro (_|j)
    · exact direct none ⟨trivial,le_rfl⟩
    · have a := expand p i (r := fun e => extend s e ∧ w j ≤ score w b e)
        (fun _ he => he) (fun he => ⟨trivial, he.2.trans hb⟩) (g.span j)
      by_cases eq : j = i
      · subst j
        simp only [splitEdge, score]
        exact a.trans (reversePath (direct (p := splitEdge p i)
          (s := fun e => extend s e ∧ w i ≤ score w b e) none ⟨trivial,hb⟩))
      · simpa [splitEdge,eq,score] using a

/-- Recompressing after the lift preserves every threshold on surviving
vertices, even if the weak half is missing. -/
theorem recompress (s : E → Prop) (w : E → W) {b : W} (hb : w i ≤ b)
    (t : W) (x y : V) :
    Path (splitEdge p i) (fun e => extend s e ∧ t ≤ score w b e) (some x) (some y) ↔
      Path p (fun e => s e ∧ t ≤ w e) x y := by
  constructor
  · intro h
    exact contract p i (s := fun e => s e ∧ t ≤ w e) (fun _ he => he) h
  · exact expand p i (s := fun e => s e ∧ t ≤ w e) (r := fun e => extend s e ∧ t ≤ score w b e) (fun _ he => he) (fun he => ⟨trivial,he.2.trans hb⟩)

omit [LinearOrder W] [DecidableEq E] in
/-- A selected-type loss is detected exactly by the compressed test. -/
theorem lost_iff (s : E → Prop) (w : E → W) (b : W) (selected : W → Prop) :
    (∃ e, ¬ extend s e ∧ selected (score w b e)) ↔
      ∃ e, ¬ s e ∧ selected (w e) := by
  constructor
  · rintro ⟨_|e,h,hsel⟩
    · exact (h trivial).elim
    · exact ⟨e,h,hsel⟩
  · rintro ⟨e,h,hsel⟩
    exact ⟨some e,h,hsel⟩

end URMForestLift
#print axioms URMForestLift.recompress
#print axioms URMForestLift.lost_iff
#print axioms URMForestLift.splitGreedy
#print axioms URMForestLift.Greedy.threshold
