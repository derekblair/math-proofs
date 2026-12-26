import URMTerm

namespace URMPortEncoding.Logic

/-- A deterministic bottom-up automaton. A color supplies the free
variable bits at a leaf. Transitions never inspect vertex identities. -/
structure Automaton (L C : Type) where
  State : Type
  finite : Fintype State
  eq : DecidableEq State
  leaf : L → C → State
  merge : State → State → State
  relabel : (L → L) → State → State
  add : (L → L → Prop) → State → State
  final : State → Bool

attribute [instance] Automaton.finite Automaton.eq

namespace Automaton
variable {V L C : Type} (a b : Automaton L C)

def run (c : V → C) : Term V L → a.State
  | .vertex x i => a.leaf i (c x)
  | .union l r => a.merge (run c l) (run c r)
  | .rename t f => a.relabel f (run c t)
  | .join t R => a.add R (run c t)

theorem local_run (t : Term V L) {c d : V → C} (e : ∀ x ∈ t.support, c x = d x) :
    a.run c t = a.run d t := by
  induction t with
  | vertex x i => rw [run,run,e x (by simp [Term.support])]
  | union l r il ir =>
    rw [Term.support] at e
    rw [run,run,il (fun x h => e x (Or.inl h)),ir (fun x h => e x (Or.inr h))]
  | rename t f ih => rw [run,run,ih e]
  | join t R ih => rw [run,run,ih e]

def complement : Automaton L C :=
  { a with final := fun s => !a.final s }

theorem complement_run (c : V → C) (t : Term V L) :
    a.complement.run c t = a.run c t := by
  induction t <;> simp_all [run,complement]

def product : Automaton L C where
  State := a.State × b.State
  finite := inferInstance
  eq := inferInstance
  leaf i x := (a.leaf i x,b.leaf i x)
  merge x y := (a.merge x.1 y.1,b.merge x.2 y.2)
  relabel f x := (a.relabel f x.1,b.relabel f x.2)
  add R x := (a.add R x.1,b.add R x.2)
  final x := a.final x.1 && b.final x.2

theorem product_run (c : V → C) (t : Term V L) :
    (a.product b).run c t = (a.run c t,b.run c t) := by
  induction t <;> simp_all [run,product]

variable (d : Automaton L (Bool × C))

abbrev project : Automaton L C where
  State := Finset d.State
  finite := inferInstance
  eq := inferInstance
  leaf i x := Finset.univ.image fun bit => d.leaf i (bit,x)
  merge := Finset.image₂ d.merge
  relabel f s := s.image (d.relabel f)
  add R s := s.image (d.add R)
  final s := decide (∃ x ∈ s, d.final x = true)

def mark (bits : V → Bool) (c : V → C) (x : V) := (bits x,c x)

theorem project_run (c : V → C) (t : Term V L) (ok : t.Valid) (z : d.State) :
    z ∈ d.project.run c t ↔ ∃ bits : V → Bool, d.run (mark bits c) t = z := by
  classical
  induction t generalizing z with
  | vertex x i =>
    rw [run]
    change z ∈ Finset.univ.image (fun bit => d.leaf i (bit,c x)) ↔ _
    simp only [Finset.mem_image, Finset.mem_univ, true_and,run,mark]
    exact ⟨fun ⟨b,e⟩ => ⟨fun _ => b,e⟩,fun ⟨f,e⟩ => ⟨f x,e⟩⟩
  | rename t f ih =>
    rw [run]
    change z ∈ (d.project.run c t).image (d.relabel f) ↔ _
    simp only [Finset.mem_image,ih ok,run]
    exact ⟨fun ⟨_,⟨bits,e⟩,k⟩ => ⟨bits,by rw [e,k]⟩,
      fun ⟨bits,e⟩ => ⟨_,⟨bits,rfl⟩,e⟩⟩
  | join t R ih =>
    rw [run]
    change z ∈ (d.project.run c t).image (d.add R) ↔ _
    simp only [Finset.mem_image,ih ok,run]
    exact ⟨fun ⟨_,⟨bits,e⟩,k⟩ => ⟨bits,by rw [e,k]⟩,
      fun ⟨bits,e⟩ => ⟨_,⟨bits,rfl⟩,e⟩⟩
  | union l r il ir =>
    rw [Term.Valid] at ok
    rw [run]
    change z ∈ Finset.image₂ d.merge (d.project.run c l) (d.project.run c r) ↔ _
    simp only [Finset.mem_image₂,il ok.2.1,ir ok.2.2,run]
    constructor
    · rintro ⟨_,⟨f,rfl⟩,_,⟨g,rfl⟩,e⟩
      let h := fun x => if x ∈ l.support then f x else g x
      have left : d.run (mark h c) l = d.run (mark f c) l :=
        d.local_run l fun x hx => by simp [mark,h,hx]
      have right : d.run (mark h c) r = d.run (mark g c) r :=
        d.local_run r fun x hx => by simp [mark,h,Set.disjoint_right.mp ok.1 hx]
      exact ⟨h,by rw [left,right,e]⟩
    · rintro ⟨bits,e⟩
      exact ⟨_,⟨bits,rfl⟩,_,⟨bits,rfl⟩,e⟩

end Automaton

/-- Monadic quantification over any supplied finite-state atomic predicates. -/
inductive Query (L : Type) : Type → Type 1 where
  | atom {C} (a : Automaton L C) : Query L C
  | neg {C} (a : Query L C) : Query L C
  | conj {C} (a b : Query L C) : Query L C
  | ex {C} (a : Query L (Bool × C)) : Query L C

namespace Query
open Automaton
variable {V L C : Type}

def compile : {C : Type} → Query L C → Automaton L C
  | _, .atom a => a
  | _, .neg a => a.compile.complement
  | _, .conj a b => a.compile.product b.compile
  | _, .ex a => a.compile.project

def meaning (t : Term V L) : {C : Type} → Query L C → (V → C) → Prop
  | _, .atom a, c => a.final (a.run c t) = true
  | _, .neg a, c => ¬ meaning t a c
  | _, .conj a b, c => meaning t a c ∧ meaning t b c
  | _, .ex a, c => ∃ bits : V → Bool, meaning t a (mark bits c)

theorem compile_spec (t : Term V L) (ok : t.Valid) (q : Query L C) (c : V → C) :
    q.compile.final (q.compile.run c t) = true ↔ meaning t q c := by
  induction q with
  | atom a => rfl
  | neg a ih =>
    rw [compile,complement_run,meaning,← ih]
    change (!a.compile.final (a.compile.run c t)) = true ↔ _
    simp
  | conj a b ia ib =>
    rw [compile,product_run,meaning,← ia,← ib]
    change (a.compile.final (a.compile.run c t) && b.compile.final (b.compile.run c t)) = true ↔ _
    simp only [Bool.and_eq_true]
  | ex a ih =>
    rw [compile,meaning]
    change decide (∃ x ∈ a.compile.project.run c t, a.compile.final x = true) = true ↔ _
    simp only [decide_eq_true_eq,project_run _ c t ok]
    constructor
    · rintro ⟨_,⟨bits,rfl⟩,e⟩
      exact ⟨bits,(ih _).mp e⟩
    · rintro ⟨bits,e⟩
      exact ⟨_,⟨bits,rfl⟩,(ih _).mpr e⟩

end Query
end URMPortEncoding.Logic
