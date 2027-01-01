import MathProofs.HasseJump.ExtremaCache
import MathProofs.HasseJump.CliqueOrient

/-! # Count each arc at the highest link that supplies it

The relation of future links is pulled back through each paint. This
handles partial overlaps as well as literal repetitions of a link.
-/
namespace HasseJump.Extrema
open Finset Sheets Clique
open scoped Classical
noncomputable section

abbrev Later (K : Type) := K → K → Prop
abbrev Ink (K : Type) := Bool × K

variable {V K : Type}

def shadow (F : Later K) (i j : K) : Later K :=
  fun a b => F a b ∨ a = i ∧ b = j

def pull (F : Later K) (q : K → K) : Later K := fun a b => F (q a) (q b)

variable [DecidableEq V] [DecidableEq K]

def active (t : Term V K) (F : Later K) : Arcs V := fun x y =>
  decide (x ∈ t.verts ∧ y ∈ t.verts ∧ t.edge true x y ∧ ¬ F (t.color x) (t.color y))

def ink (t : Term V K) (b : Bool) (x : V) : Ink K := (b,t.color x)

theorem active_iff {t : Term V K} {F : Later K} {x y : V} :
    active t F x y = true ↔
      x ∈ t.verts ∧ y ∈ t.verts ∧ t.edge true x y ∧ ¬ F (t.color x) (t.color y) :=
  by simp only [active,decide_eq_true_eq]

theorem active_ends [Fintype V] (t : Term V K) (F : Later K) :
    endsOf (active t F) ⊆ t.verts := by
  intro x hx
  rcases mem_endsOf.mp hx with ⟨y,e⟩|⟨y,e⟩
  · exact (active_iff.mp e).1
  · exact (active_iff.mp e).2.1

theorem active_paint (t : Term V K) (F : Later K) (i j : K) :
    active (.paint i j t) F = active t (pull F (Term.recode i j)) := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [active_iff,Term.verts,Term.color,Term.edge,pull]

theorem shadow_skip (t : Term V K) (F : Later K) {i j : K} (h : F i j) :
    active (.link i j t) F = active t (shadow F i j) := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [active_iff,Term.verts,Term.color,Term.edge,Term.rect,shadow]
  by_cases a : t.color x = i
  · by_cases b : t.color y = j
    · simp [a,b,h]
    · simp [b]
  · simp [a]

theorem ink_group (b : Bool) (t : Term V K) (i : K) (x : V) :
    x ∈ group t.verts (ink t b) (b,i) ↔ x ∈ t.verts ∧ t.color x = i := by
  simp [group,ink]

theorem shadow_fresh (t : Term V K) (b : Bool) (F : Later K) (i j : K) :
    ∀ x ∈ group t.verts (ink t b) (b,i), ∀ y ∈ group t.verts (ink t b) (b,j),
      active t (shadow F i j) x y = false := by
  intro x hx y hy
  exact Bool.eq_false_iff.mpr fun e => (active_iff.mp e).2.2.2
    (.inr ⟨((ink_group _ _ _ _).mp hx).2,((ink_group _ _ _ _).mp hy).2⟩)

theorem shadow_fill (t : Term V K) (b : Bool) (F : Later K) {i j : K} (h : ¬ F i j) :
    active (.link i j t) F = fill (active t (shadow F i j))
      (group t.verts (ink t b) (b,i)) (group t.verts (ink t b) (b,j)) := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [filled,ink_group,active_iff,Term.verts,Term.color,Term.edge,Term.rect,shadow]
  by_cases a : t.color x = i
  · by_cases d : t.color y = j
    · simp [a,d,h]
    · simp [d]
  · simp [a]

variable {l r : Term V K}

theorem active_fork (h : (Term.fork l r).Valid) (F : Later K) :
    active (.fork l r) F = unionR (active l F) (active r F) := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [unionR_true,active_iff,active_iff,active_iff,Term.verts,Term.edge,Term.color,Term.color]
  by_cases a : x ∈ l.verts
  · by_cases b : y ∈ l.verts
    · simp [a,b,h.2.2 x a]
    · simp [a,b,h.2.2 x a]
  · by_cases b : y ∈ l.verts
    · simp [a,b,h.2.2 y b]
    · simp only [mem_union,a,b,false_or,if_false,false_and]
      tauto

def banks (l r : Term V K) (x : V) : Ink K :=
  if x ∈ l.verts then ink l false x else ink r true x

theorem banks_left (l r : Term V K) : ∀ x ∈ l.verts, banks l r x = ink l false x :=
  fun _ hx => ite_eq_left hx

theorem banks_right (h : (Term.fork l r).Valid) :
    ∀ x ∈ r.verts, banks l r x = ink r true x :=
  fun x hx => ite_eq_right (fun a => h.2.2 x a hx)

theorem banks_sep (h : (Term.fork l r).Valid) : Separate l.verts r.verts (banks l r) := by
  refine ⟨disjoint_left.mpr (fun x hx hy => h.2.2 x hx hy),?_⟩
  rw [pins_eq (banks_left l r),pins_eq (banks_right h)]
  apply disjoint_left.mpr
  intro i a b
  obtain ⟨x,_,e⟩ := mem_image.mp (mem_product.mp a).1
  obtain ⟨y,_,f⟩ := mem_image.mp (mem_product.mp b).1
  have bad : false = true := congrArg Prod.fst (e.trans f.symm)
  contradiction

def shift (b : Bool) (i : Ink K) : Ink K := (b,i.2)

theorem banks_color (l r : Term V K) (b : Bool) :
    ink (.fork l r) b = shift b ∘ banks l r := by
  funext x
  by_cases a : x ∈ l.verts <;> simp [ink,Term.color,banks,a,shift]

def rename (i j : K) (k : Ink K) : Ink K := (k.1,Term.recode i j k.2)

theorem paint_color (t : Term V K) (b : Bool) (i j : K) :
    ink (.paint i j t) b = rename i j ∘ ink t b := by
  funext x
  simp only [ink,Term.color,rename,Function.comp_apply]

end
end HasseJump.Extrema
