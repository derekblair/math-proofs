import URMEdgeView

namespace URMForestLift.Reduction.Incidence
variable {U V E W : Type} [LinearOrder W]

/-- An undirected scored support in a common vertex universe. Parallel
occurrences are handled before projection. In a forest a pair is unique. -/
abbrev Net (U W : Type) := U → U → W → Prop

def net (p : E → V × V) (w : E → W) (s : E → Prop) (f : V → U) : Net U W :=
  fun u v q => ∃ i, s i ∧ w i = q ∧ Same ((p i).map f f) (u,v)

def plus (F G : Net U W) : Net U W := fun u v q => F u v q ∨ G u v q

def Free (F : Net U W) (x : U) :=
  ∀ u v q, F u v q → u ≠ x ∧ v ≠ x

abbrev Paint (U : Type) := U → Fin 3

def Legal (F : Net U W) (ok : U → Prop) (t : W → Prop) (c : Paint U) :=
  ∀ u v q, F u v q → ok u → ok v → t q → c u = c v

def Fits (F : Net U W) (S ok : U → Prop) (t : W → Prop) (c : Paint U) :=
  ∃ d, Legal F ok t d ∧ ∀ u, S u → d u = c u

variable {F G H : Net U W} {S B ok : U → Prop} {t : W → Prop} {c d : Paint U} {x : U}

omit [LinearOrder W] in
theorem legal_net {p : E → V × V} {w : E → W} {s : E → Prop} {f : V → U} :
    Legal (net p w s f) ok t c ↔
    ∀ i, s i → ok (f (p i).1) → ok (f (p i).2) → t (w i) →
      c (f (p i).1) = c (f (p i).2) := by
  constructor
  · exact fun a i hi => a _ _ _ ⟨i,hi,rfl,.inl rfl⟩
  · rintro a u v q ⟨i,hi,rfl,h|h⟩ hu hv ht
    · have eq : f (p i).1 = u ∧ f (p i).2 = v := Prod.ext_iff.mp h
      rw [← eq.1] at hu
      rw [← eq.2] at hv
      rw [← eq.1,← eq.2]
      exact a i hi hu hv ht
    · have eq : f (p i).1 = v ∧ f (p i).2 = u := Prod.ext_iff.mp h
      rw [← eq.2] at hu
      rw [← eq.1] at hv
      rw [← eq.2,← eq.1]
      exact (a i hi hv hu ht).symm

omit [LinearOrder W] in
theorem legal_plus : Legal (plus F G) ok t c ↔ Legal F ok t c ∧ Legal G ok t c :=
  ⟨fun h => ⟨fun u v q a => h u v q (.inl a),fun u v q a => h u v q (.inr a)⟩,
    fun h u v q a => a.elim (h.1 u v q) (h.2 u v q)⟩

omit [LinearOrder W] in
theorem Legal.edit (h : Legal F ok t c) (off : Free F x)
    (eq : ∀ u, u ≠ x → d u = c u) : Legal F ok t d := by
  intro u v q e hu hv hq
  have pair := off u v q e
  rw [eq _ pair.1,eq _ pair.2,h u v q e hu hv hq]

def mark (i : Fin 3) (j : Fin 3) : Fin 3 := if j = i then 1 else 0

open Classical in
noncomputable def probe (x : U) (c : Paint U) (i : Fin 3) : Paint U :=
  fun u => if u = x then 0 else mark i (c u)

/-- Three colors independent after deleting x. Each class separately
forces a conflict with x when x is restored. Only S is prescribed. -/
def Fork (F : Net U W) (S : U → Prop) (x : U) :=
  ∃ c, Fits F S (· ≠ x) (fun _ => True) c ∧
    ∀ i, ¬ Fits F S (fun _ => True) (fun _ => True) (probe x c i)

def Stable (B : U → Prop) (F : Net U W) (S : U → Prop) :=
  ∀ x, S x → B x ∨ Fork F S x

omit [LinearOrder W] in
theorem no_fork (few : ∀ d : Paint U, ∃ i, ∀ u v q, F u v q →
    (u = x → v ≠ x → d v ≠ i) ∧ (v = x → u ≠ x → d u ≠ i)) : ¬ Fork F S x := by
  classical
  rintro ⟨c,⟨d,law,eq⟩,bad⟩
  obtain ⟨i,hi⟩ := few d
  apply bad i
  refine ⟨probe x d i,?_,fun u h => by simp only [probe,eq u h]⟩
  intro u v q e _ _ _
  by_cases a : u = x
  · by_cases b : v = x
    · rw [a,b]
    · simp [probe,mark,a,b,(hi u v q e).1 a b]
  · by_cases b : v = x
    · simp [probe,mark,a,b,(hi u v q e).2 b a]
    · simp only [probe,if_neg a,if_neg b,law u v q e a b trivial]

omit [LinearOrder W] in
theorem Free.no_fork (h : Free F x) : ¬ Fork F S x := by
  apply Incidence.no_fork
  exact fun _ => ⟨0,fun u v q e =>
    ⟨fun a => ((h u v q e).1 a).elim,fun b => ((h u v q e).2 b).elim⟩⟩

/-- A probe may block arbitrary observed vertices and restrict to any
upper set of scores. Hidden vertices must remain available. -/
def Agree (F G : Net U W) (S : U → Prop) :=
  ∀ ok : U → Prop, (∀ u, ¬ S u → ok u) → ∀ t : W → Prop, Monotone t →
    ∀ c, Fits F S ok t c ↔ Fits G S ok t c

theorem Agree.symm (h : Agree F G S) : Agree G F S :=
  fun a b q r c => (h a b q r c).symm

theorem Agree.stable (h : Agree F G S) (a : Stable B F S) : Stable B G S := by
  intro u hu
  rcases a u hu with hb|⟨c,hit,miss⟩
  · exact .inl hb
  right
  have mono : Monotone (fun _ : W => True) := fun _ _ _ _ => trivial
  refine ⟨c,(h (· ≠ u) (by rintro _ no rfl; exact no hu) _ mono c).mp hit,?_⟩
  exact fun i z => miss i ((h (fun _ => True) (fun _ _ => trivial) _ mono (probe u c i)).mpr z)

/-- A comparison can be composed in either direction even when the
survivors of the two reduction orders are not known in advance. -/
def Related (B : U → Prop) (F G : Net U W) :=
  ∀ S, Stable B F S ∨ Stable B G S → Agree F G S

theorem Related.refl (B : U → Prop) (F : Net U W) : Related B F F :=
  fun _ _ _ _ _ _ _ => Iff.rfl

theorem Related.symm (h : Related B F G) : Related B G F :=
  fun S s => (h S (or_comm.mp s)).symm

theorem Related.trans (h : Related B F G) (k : Related B G H) : Related B F H := by
  intro S s
  have mid : Stable B G S := by
    rcases s with a|a
    · exact (h S (.inl a)).stable a
    · exact (k S (.inr a)).symm.stable a
  exact fun ok ho t ht c => (h S (.inr mid) ok ho t ht c).trans (k S (.inl mid) ok ho t ht c)

theorem Related.plus_comm (B : U → Prop) (F G : Net U W) :
    Related B (plus F G) (plus G F) := by
  have eq : plus F G = plus G F := by funext u v w; exact propext or_comm
  rw [eq]
  exact .refl _ _

end URMForestLift.Reduction.Incidence
#print axioms URMForestLift.Reduction.Incidence.legal_net
#print axioms URMForestLift.Reduction.Incidence.legal_plus
#print axioms URMForestLift.Reduction.Incidence.Legal.edit
#print axioms URMForestLift.Reduction.Incidence.no_fork
#print axioms URMForestLift.Reduction.Incidence.Free.no_fork
#print axioms URMForestLift.Reduction.Incidence.Agree.symm
#print axioms URMForestLift.Reduction.Incidence.Agree.stable
#print axioms URMForestLift.Reduction.Incidence.Related.refl
#print axioms URMForestLift.Reduction.Incidence.Related.symm
#print axioms URMForestLift.Reduction.Incidence.Related.trans
#print axioms URMForestLift.Reduction.Incidence.Related.plus_comm
