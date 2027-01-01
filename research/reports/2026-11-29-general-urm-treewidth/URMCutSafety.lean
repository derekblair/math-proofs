import URMObstruction

namespace URMForestLift.Reduction.Cut
open Finset

abbrev Score := ℚ ×ₗ Bool

/-- Edges of a piece before or after a scan. Unused names impose no conditions. -/
structure Net (I V : Type) where
  pair : I → V × V
  score : I → Score
  used : I → Prop

variable {I V : Type} (N : Net I V)

def flip (a b : Bool) : Bool := decide (a ≠ b)

theorem flip_zero (a b : Bool) : flip a b = false ↔ a = b := by simp [flip]

theorem rectangle (a b c d : Bool) :
    flip (flip a b) (flip c d) = flip (flip a c) (flip b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem constant_on {p : I → V × V} {s : I → Prop} (f : V → Bool)
    (h : ∀ i, s i → f (p i).1 = f (p i).2) {x y} (walk : Path p s x y) : f x = f y := by
  induction walk with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := step
    · exact ih.trans (h i hi)
    · exact ih.trans (h i hi).symm

def delta (f : V → Bool) (i : I) := flip (f (N.pair i).1) (f (N.pair i).2)

theorem delta_add (f g : V → Bool) (i : I) :
    delta N (fun x => flip (f x) (g x)) i = flip (delta N f i) (delta N g i) :=
  rectangle _ _ _ _

/-- At the threshold t, stronger edges impose zero difference and
the tied occurrences independently request the bits in d. -/
def Paint (t : Score) (d : I → Bool) (f : V → Bool) :=
  ∀ i, N.used i → t ≤ N.score i →
    delta N f i = if N.score i = t then d i else false

def Free (t : Score) := ∀ d, ∃ f, Paint N t d f

def Safe := ∀ t : Score, (ofLex t).2 = false → Free N t

theorem single_cut (i : I) (ok : ¬ Bypass N.pair N.score N.used i) :
    ∃ f, delta N f i = true ∧ ∀ j, N.used j → N.score i ≤ N.score j → j ≠ i →
      delta N f j = false := by
  classical
  let a := fun j => N.used j ∧ N.score i ≤ N.score j ∧ j ≠ i
  let f := fun x => decide (Path N.pair a (N.pair i).1 x)
  have one : f (N.pair i).1 = true := decide_eq_true Relation.ReflTransGen.refl
  have zero : f (N.pair i).2 = false := decide_eq_false ok
  refine ⟨f,?_,?_⟩
  · rw [delta,one,zero]; rfl
  intro j hj ge ne
  apply (flip_zero _ _).mpr
  have e := direct (p := N.pair) (s := a) j ⟨hj,ge,ne⟩
  exact decide_eq_decide.mpr ⟨fun h => h.trans e,fun h => h.trans (reversePath e)⟩

/-- Superpose the fundamental cuts of a finite set of tied bridges. -/
theorem paint_set (t : Score) (D : Finset I)
    (good : ∀ i ∈ D, N.score i = t ∧ ¬ Bypass N.pair N.score N.used i) :
    ∃ f, ∀ i, N.used i → t ≤ N.score i → (delta N f i = true ↔ i ∈ D) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => false,fun i _ _ => ?_⟩
    simp [delta,flip]
  | @insert j D fresh ih =>
    obtain ⟨eq,bridge⟩ := good j (mem_insert_self _ _)
    obtain ⟨f,hf⟩ := ih (fun i hi => good i (mem_insert_of_mem hi))
    obtain ⟨g,one,other⟩ := single_cut N j bridge
    refine ⟨fun x => flip (f x) (g x),?_⟩
    intro i hi ge
    rw [delta_add,mem_insert]
    by_cases e : i = j
    · subst i
      have no : delta N f j ≠ true := mt (hf j hi ge).mp fresh
      have zero : delta N f j = false := by simpa using no
      simp [one,zero,flip]
    · rw [other i hi (eq.symm ▸ ge) e]
      simpa [e,flip] using hf i hi ge

theorem free_iff [Finite I] (t : Score) :
    Free N t ↔ ∀ i, N.used i → N.score i = t → ¬ Bypass N.pair N.score N.used i := by
  classical
  constructor
  · intro free i hi eq path
    obtain ⟨f,hf⟩ := free (fun j => decide (j = i))
    have one : delta N f i = true := by simpa [eq] using hf i hi eq.ge
    have same : f (N.pair i).1 = f (N.pair i).2 := by
      apply constant_on f _ path
      intro j hj
      apply (flip_zero _ _).mp
      simpa [delta,hj.2.2] using hf j hj.1 (eq ▸ hj.2.1)
    exact Bool.false_ne_true (((flip_zero _ _).mpr same).symm.trans one)
  · intro ok d
    letI := Fintype.ofFinite I
    let D := univ.filter fun i => N.used i ∧ N.score i = t ∧ d i = true
    obtain ⟨f,hf⟩ := paint_set N t D (by
      intro i hi
      obtain ⟨_,hu,eq,_⟩ := mem_filter.mp hi
      exact ⟨eq,ok i hu eq⟩)
    refine ⟨f,fun i hi ge => Bool.eq_iff_iff.mpr ?_⟩
    rw [hf i hi ge]
    by_cases e : N.score i = t <;> simp [D,hi,e]

theorem safe_iff [Finite I] {s : I → Prop} (run : On N.pair N.score N.used s) :
    Safe N ↔ ∀ i, N.used i → (ofLex (N.score i)).2 = false → s i := by
  refine Iff.trans ?_ (run.survive_iff (fun w => (ofLex w).2 = false)).symm
  exact ⟨fun h i hi sel => (free_iff N _).mp (h _ sel) i hi rfl,
    fun h t sel => (free_iff N t).mpr fun i hi eq => h i hi (by rw [eq]; exact sel)⟩

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.flip_zero
#print axioms URMForestLift.Reduction.Cut.rectangle
#print axioms URMForestLift.Reduction.Cut.constant_on
#print axioms URMForestLift.Reduction.Cut.delta_add
#print axioms URMForestLift.Reduction.Cut.single_cut
#print axioms URMForestLift.Reduction.Cut.paint_set
#print axioms URMForestLift.Reduction.Cut.free_iff
#print axioms URMForestLift.Reduction.Cut.safe_iff
