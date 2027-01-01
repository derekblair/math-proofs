import MathProofs.Erdos151.RamseyLabels

/-! A certificate supplies demands, not a coloring or an assumed
classification. The checker tries every possible label at each step.
An edge within a label class closes that branch immediately. -/
open Finset
namespace Erdos151

variable {q d : ℕ} {E : Fin q → Fin q → Bool} {L : Fin q → Finset (Fin d)}

inductive Demand (q d : ℕ) where
  | pair (x y : Fin q)
  | eight (a b : Fin d) (I : List (Fin q))

def grow (A : Fin d → List (Fin q)) (i : Fin d) (s : List (Fin q)) :
    Fin d → List (Fin q) := fun j => if j = i then s ++ A i else A j

theorem Carries.grow_at {p : Fin d ≃ Fin d} {A : Fin d → List (Fin q)}
    (h : Carries L p A) (i : Fin d) {s : List (Fin q)}
    (ok : ∀ x ∈ s, p i ∈ L x) : Carries L p (grow A i s) := by
  intro j x m
  by_cases e : j = i
  · subst j
    simp only [grow,ite_true,List.mem_append] at m
    exact m.elim (ok x) (h i x)
  rw [grow,ite_eq_right e] at m
  exact h j x m

def eightCheck (E : Fin q → Fin q → Bool) (I : List (Fin q)) : Bool :=
  decide (I.toFinset.card = 8 ∧ ∀ x ∈ I, ∀ y ∈ I, E x y = false)

def refute (diagonal : Bool) (E : Fin q → Fin q → Bool) :
    List (Demand q d) → (Fin d → List (Fin q)) → Bool
  | [], _ => false
  | .pair x y :: tail, A =>
    demandAt diagonal E x y && decide (∀ i, conflicts E [x,y] (A i) = true ∨
      refute diagonal E tail (grow A i [x,y]) = true)
  | .eight a b I :: tail, A =>
    decide (a ≠ b) && eightCheck E I &&
      decide (∀ i ∈ [a,b], ∀ x ∈ I, conflicts E [x] (A i) = true ∨
        refute diagonal E tail (grow A i [x]) = true)

theorem refute_sound {diagonal : Bool} (r : LabelRules E L diagonal) {p : Fin d ≃ Fin d}
    {A : Fin d → List (Fin q)} {steps : List (Demand q d)}
    (h : Carries L p A) (ok : refute diagonal E steps A = true) : False := by
  induction steps generalizing A with
  | nil => simp [refute] at ok
  | cons step tail ih =>
    have close (i : Fin d) (s : List (Fin q)) (support : ∀ x ∈ s, p i ∈ L x)
        (c : conflicts E s (A i) = true ∨ refute diagonal E tail (grow A i s) = true) : False :=
      c.elim (fun e => r.different support (h i) e rfl) (ih (h.grow_at i support))
    cases step with
    | pair x y =>
      simp only [refute,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨u,ux,uy⟩ := r.pair x y ok.1
      obtain ⟨i,rfl⟩ := p.surjective u
      apply close i [x,y] _ (ok.2 i)
      intro z m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact ux
      · exact uy
    | eight a b I =>
      simp only [refute,Bool.and_eq_true,decide_eq_true_eq,eightCheck] at ok
      obtain ⟨⟨ne,n,f⟩,all⟩ := ok
      obtain ⟨x,m,u⟩ := r.hit _ n (fun x hx y hy =>
        f x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)) _ _ (p.injective.ne ne)
      have t := List.mem_toFinset.mp m
      rcases u with ha|hb
      · exact close a [x] (by simpa only [List.mem_singleton,forall_eq] using ha)
          (all a (by simp) x t)
      · exact close b [x] (by simpa only [List.mem_singleton,forall_eq] using hb)
          (all b (by simp) x t)

structure ExtensionCert (q d : ℕ) where
  seed : Fin d → Fin q × Fin q
  steps : List (Demand q d)

def checkExtension (E : Fin q → Fin q → Bool) (C : ExtensionCert q d) (diagonal : Bool := true) : Bool :=
  basisCheck E C.seed diagonal && refute diagonal E C.steps (fun i => [(C.seed i).1,(C.seed i).2])

theorem no_labels {C : ExtensionCert q d} {diagonal : Bool} (ok : checkExtension E C diagonal = true)
    (r : LabelRules E L diagonal) : False := by
  obtain ⟨basis,done⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,h⟩ := r.basis basis
  exact refute_sound r h done

/-- Rows are natural-number bit masks. Only adjacency lookups are used.
A missing row decodes to the empty set. -/
def bitGraph (q : ℕ) (rows : List ℕ) (x y : Fin q) : Bool :=
  (rows.getD x.val 0).testBit y.val

def Unextendible (d : ℕ) (E : Fin q → Fin q → Bool) : Prop :=
  ∀ L : Fin q → Finset (Fin d), LabelRules E L true → False

theorem certifies {C : ExtensionCert q d} (ok : checkExtension E C = true) :
    Unextendible d E := fun _ r => no_labels ok r

theorem Unextendible.reject {X : Fin q → Finset (Fin q)}
    (u : Unextendible d E) {p : Fin q ≃ Fin q} (copy : Represents X E p)
    (lo r a b : ℕ) : layerTest 9 lo r a b X L = false := by
  cases e : layerTest 9 lo r a b X L with
  | false => rfl
  | true => exact (u _ (rules_of_layer e copy)).elim

end Erdos151
