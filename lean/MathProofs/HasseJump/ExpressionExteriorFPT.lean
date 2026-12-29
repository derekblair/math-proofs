import MathProofs.HasseJump.ExpressionExteriorOrder
import MathProofs.HasseJump.ExpressionAssemblyFPT

/-! # Composing a generator of supports with guided synthesis

Measure time and output size on a family by the unrestricted minimum
palette. No palette bound needs to be evaluated by the machine.
-/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Slots.Syntax
open Parts (ByPalette vertices_bound)
open Profiles (width)
open Cuts.Numeric (Masks)

def Fast {B : Type} [Code B] (M : CostModel) (d : Bool) (A : Poset → Prop) (f : Poset → B) :=
  ∃ t, M.Runs f t ∧ ByPalette d A (fun p => t p + csize (f p))

variable {B C : Type} [Code B] [Code C] {M : CostModel} {d : Bool}
  {A : Poset → Prop} {f : Poset → B} {g : ℕ → ℕ}

theorem fast_input (M : CostModel) (d : Bool) (A : Poset → Prop) :
    Fast M d A (fun p => p) := by
  obtain ⟨t,run,cost⟩ := (PTS.ident (M := M) (α := Poset)).1
  exact ⟨t,run,((vertices_bound d A).poly polyIn_csize_posets).poly (cost.add PolyIn.self)⟩

theorem Fast.pair {z : Poset → C} (h : Fast M d A f) (r : Fast M d A z) :
    Fast M d A (fun p => (f p,z p)) := by
  obtain ⟨t,run,a⟩ := h
  obtain ⟨u,call,b⟩ := r
  refine ⟨_,M.pair run call,(a.add b).poly ((PolyIn.self.add (PolyIn.const 1)).mono ?_)⟩
  intro p
  rw [csize_prod]
  omega

theorem Fast.post {z : B → C} (h : Fast M d A f) (r : PTS M z) :
    Fast M d A (fun p => z (f p)) := by
  obtain ⟨t,run,a⟩ := h
  obtain ⟨u,call,b⟩ := r.1
  have size : ByPalette d A (fun p => csize (f p)) :=
    a.poly (PolyIn.self.mono fun _ => Nat.le_add_left _ _)
  have clock : ByPalette d A t := a.poly (PolyIn.self.mono fun _ => Nat.le_add_right _ _)
  have after := size.poly (PolyIn.comp (f := f) (b.add r.2) PolyIn.self)
  refine ⟨_,M.comp run call,(clock.add after).poly (PolyIn.self.mono ?_)⟩
  intro p
  rw [Nat.add_assoc]

def Usable (d : Bool) (A : Poset → Prop) (g : ℕ → ℕ) (D : Poset → Masks) :=
  ∀ p, A p → AdmitsOn d p (D p) (g (width d p))

def request (D : Poset → Masks) (p : Poset) : Input := (p,D p)

theorem Fast.synthesize {D : Poset → Masks} (gen : Fast M d A D) (ok : Usable d A g D) :
    Fast M d A (fun p => solve d (request D p)) := by
  obtain ⟨t,run,a⟩ := (fast_input M d A).pair gen
  have clock : ByPalette d A t := a.poly (PolyIn.self.mono fun _ => Nat.le_add_right _ _)
  have size : ByPalette d A (fun p => csize (request D p)) :=
    a.poly (PolyIn.self.mono fun _ => Nat.le_add_left _ _)
  have cap : ByPalette d A (fun p => volume (winner d (request D p))) := by
    refine ⟨fun k => volume (g k),0,fun p hp => ?_⟩
    rw [pow_zero,mul_one]
    exact volume_mono (winner_le (q := request D p) (ok p hp))
  have budget : ByPalette d A (fun p => effort d (request D p)) := cap.add size
  obtain ⟨⟨u,call,b⟩,c⟩ := time d M
  have finalCost := budget.poly (PolyIn.comp (f := request D) (b.add c) PolyIn.self)
  refine ⟨_,M.comp run call,(clock.add finalCost).poly (PolyIn.self.mono ?_)⟩
  intro p
  exact (Nat.add_assoc (t p) (u (request D p)) (csize (solve d (request D p)))).le

theorem Fast.intervals {xs : Poset → List ℕ} (h : Fast M d A xs) :
    Fast M d A (fun p => Exterior.intervals p.code.N (xs p)) := by
  have build : PTS M fun q : Poset × List ℕ => Exterior.intervals q.1.code.N q.2 :=
    pts_intervals ((PTS.fst.comp pts_posetCode).comp pts_N) PTS.snd
  exact ((fast_input M d A).pair h).post build

end HasseJump.Clique.Search.Exterior
