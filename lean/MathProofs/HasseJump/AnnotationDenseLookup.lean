import MathProofs.HasseJump.AnnotationDenseTape
import MathProofs.HasseJump.AnnotationDenseCost

/-! # Cost of the finite transition tables at a fixed palette

A fixed finite function can be implemented by branching on its input.
The construction may use a different program for each palette size.
All arithmetic on cardinality fields remains outside these tables.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense
open HasseTreedepth Param
attribute [local instance] rawFintype

def Lookup (M : CostModel) (A : Type) [Code A] [DecidableEq A] :=
  PTS M fun z : A × A => decide (z.1 = z.2)

variable {M : CostModel} {A B : Type} [Code A] [Code B]

theorem Lookup.prod [DecidableEq A] [DecidableEq B] (ha : Lookup M A) (hb : Lookup M B) :
    Lookup M (A × B) := by
  have p : PTS M fun z : (A × B) × A × B => decide (z.1.1 = z.2.1) :=
    (PTS.fst.fst'.pair PTS.snd.fst').comp ha
  have q : PTS M fun z : (A × B) × A × B => decide (z.1.2 = z.2.2) :=
    (PTS.fst.snd'.pair PTS.snd.snd').comp hb
  exact (p.and' q).of_eq fun z => by simp [Prod.ext_iff]

theorem Lookup.apply [DecidableEq A] [Fintype A] (h : Lookup M A) (f : A → B) (b : B) :
    PTS M f := by
  have build (xs : List A) : ∃ g : A → B, PTS M g ∧ ∀ x ∈ xs, g x = f x := by
    induction xs with
    | nil => exact ⟨_,PTS.const b,by simp⟩
    | cons a xs ih =>
      obtain ⟨g,hg,good⟩ := ih
      have test : PTS M fun x : A => decide (x = a) :=
        (PTS.ident.pair (PTS.const a)).comp h
      refine ⟨_,PTS.cond' test (PTS.const (f a)) hg,fun x hx => ?_⟩
      by_cases e : x = a
      · simp [e]
      · simp [e,good x ((List.mem_cons.mp hx).resolve_left e)]
  obtain ⟨g,hg,good⟩ := build (Finset.univ : Finset A).toList
  exact hg.of_eq fun x => (good x (Finset.mem_toList.mpr (Finset.mem_univ _))).symm

private theorem lookup_num [DecidableEq A] (u : A → ℕ) (inj : Function.Injective u)
    (same : ∀ a, enc (u a) = enc a) : Lookup M A := by
  have num : PTS M u := PTS.ident.recode same
  exact (PTS.eq' (PTS.fst.comp num) (PTS.snd.comp num)).of_eq fun z => by simp [inj.eq_iff]

noncomputable def number (A : Type) [Fintype A] (a : A) := (Fintype.equivFin A a).val

theorem number_inj (A : Type) [Fintype A] : Function.Injective (number A) :=
  fun _ _ h => (Fintype.equivFin A).injective (Fin.ext h)

noncomputable def finiteCode (A : Type) [Fintype A] : Code A :=
  Code.via (number A) (number_inj A)

noncomputable section

scoped instance reportCode (k : ℕ) : Code (Report (Fin k)) :=
  finiteCode _

scoped instance panelCode (k : ℕ) : Code (Panel (Fin k)) :=
  finiteCode _

end

variable {k : ℕ}

theorem lookup_report : Lookup M (Report (Fin k)) :=
  lookup_num (number _) (number_inj _) (fun _ => rfl)

theorem lookup_panel : Lookup M (Panel (Fin k)) :=
  lookup_num (number _) (number_inj _) (fun _ => rfl)

theorem lookup_colour : Lookup M (Fin k) :=
  lookup_num Fin.val (fun _ _ e => Fin.ext e) (fun _ => rfl)

theorem lookup_bool : Lookup M Bool :=
  lookup_num Bool.toNat (by intro a b; cases a <;> cases b <;> simp) (fun _ => rfl)

theorem lookup_row : Lookup M (Row (Fin k)) :=
  lookup_report.prod (show Lookup M ℕ from PTS.eq' PTS.fst PTS.snd)

theorem pts_pass : PTS M (pass (K := Fin k)) :=
  lookup_report.apply _ false

theorem pts_atom : PTS M fun z : Fin k × Bool × Bool => leaf z.1 z.2 :=
  (lookup_colour.prod (lookup_bool.prod lookup_bool)).apply _ (blank _,0)

theorem pts_joinRows : PTS M (joinRows (K := Fin k)) := by
  let U := Report (Fin k)
  let V := Panel (Fin k)
  letI : Fintype (U × U) := inferInstance
  letI : Fintype (V × V) := inferInstance
  let join := fun z : (U × U) × V × V => combine z.2.1 z.2.2 z.1.1 z.1.2
  have rule : PTS M join :=
    ((lookup_report.prod lookup_report).prod (lookup_panel.prod lookup_panel)).apply
      join (blank _)
  have z : PTS M fun z : (Row (Fin k) × Row (Fin k)) × V × V => z := PTS.ident
  have t := ((z.fst'.fst'.fst'.pair z.fst'.snd'.fst').pair z.snd').comp rule
  exact t.pair (z.fst'.fst'.snd'.add z.fst'.snd'.snd')

theorem pts_advance (f : Fin k → Fin k → Fin k → Fin k)
    (r : Fin k → Fin k → Panel (Fin k)) :
    PTS M fun z : (Fin k × Fin k) × Row (Fin k) =>
      advance (f z.1.1 z.1.2) (r z.1.1 z.1.2) z.2 := by
  let rule := fun z : (Fin k × Fin k) × Report (Fin k) =>
    step (f z.1.1 z.1.2) (r z.1.1 z.1.2) z.2
  have cost : PTS M rule :=
    ((lookup_colour.prod lookup_colour).prod lookup_report).apply rule (blank _)
  exact ((PTS.fst.pair PTS.snd.fst').comp cost).pair PTS.snd.snd'

end HasseJump.Clique.Verifier.Sparse.Dense
