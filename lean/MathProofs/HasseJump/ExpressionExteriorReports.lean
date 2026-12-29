import MathProofs.HasseJump.ExpressionExteriorEquivalence
import MathProofs.HasseJump.OrientQueryTime

/-! # Unweighted jump queries from a guide with a bounded palette

Only the palette of the tape actually returned enters the compiler.
No procedure for evaluating the bound on that palette is required.
-/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Slots.Syntax
open Parts (ByPalette)
open Profiles (width)
open scoped Classical
noncomputable section

variable {M : CostModel} {A : Poset → Prop} {g : ℕ → ℕ}

theorem Fast.compile {z : Poset → Orientation.Data} (h : Fast M false A z)
    (bound : ∀ p, A p → (z p).2.1 ≤ g (width false p))
    {B : Type} [Code B] {f : Orientation.Data → B} (charge : ℕ → ℕ)
    (cost : Within M (fun q : Orientation.Data => csize q + charge q.2.1) f) :
    Fast M false A (fun p => f (z p)) := by
  obtain ⟨t,run,a⟩ := h
  obtain ⟨⟨u,call,b⟩,c⟩ := cost
  have size : ByPalette false A (fun p => csize (z p)) :=
    a.poly (PolyIn.self.mono fun _ => Nat.le_add_left _ _)
  have clock : ByPalette false A t :=
    a.poly (PolyIn.self.mono fun _ => Nat.le_add_right _ _)
  have extra : ByPalette false A (fun p => charge (z p).2.1) := by
    refine ⟨fun k => Param.sup charge (g k),0,fun p hp => ?_⟩
    rw [pow_zero,mul_one]
    exact Param.le_sup _ (bound p hp)
  have work := (size.add extra).poly (PolyIn.comp (f := z) (b.add c) PolyIn.self)
  refine ⟨_,M.comp run call,(clock.add work).poly (PolyIn.self.mono ?_)⟩
  exact fun p => (Nat.add_assoc (t p) (u (z p)) (csize (f (z p)))).le

def Reports (M : CostModel) (A : Poset → Prop) :=
  ∃ z : Poset → Orientation.Data,
    Fast M false A (fun p => Orientation.report (z p)) ∧
    Fast M false A (fun p => Orientation.firstList (z p)) ∧
    ∀ p, A p →
      let out := Orientation.report (z p)
      out.1.map Binary.value = (List.range (p.code.N+1)).map (fun j =>
        (Finset.univ.filter fun S => Feasible (coversB p.code.rel) S ∧ cardRel S = j).card) ∧
      out.2 = jumpNumber p ∧
      ∃ w ∈ minJumpExts (R := p.code.rel) Finset.univ,
        Orientation.firstList (z p) = w.map Fin.val

theorem Tapes.reports (h : Tapes M false A g) : Reports M A := by
  obtain ⟨w,gen,ok⟩ := h
  let z : Poset → Orientation.Data := fun p => (p.code,(w p).1,(w p).2.2)
  have pack : PTS M fun q : PosetCode × Source => (q.1,q.2.1,q.2.2.2) :=
    PTS.fst.pair (PTS.snd.fst'.pair PTS.snd.snd'.snd')
  have fast : Fast M false A z :=
    ((((fast_input M false A).post pts_posetCode).pair gen).post pack)
  have bound : ∀ p, A p → (z p).2.1 ≤ g (width false p) := by
    intro p hp
    obtain ⟨k,le,t,_,e⟩ := ok p hp
    change (w p).1 ≤ _
    rw [e]
    exact le
  refine ⟨z,fast.compile bound (fun k => Compiler.allowance (4*k)) Orientation.report_time,
    fast.compile bound (fun k => Compiler.allowance (4*k+2)) Orientation.first_time,?_⟩
  intro p hp
  obtain ⟨k,_,t,pres,e⟩ := ok p hp
  have eq : z p = Orientation.input p t := by unfold z; rw [e]; rfl
  rw [eq]
  have report := Orientation.report_eq (P := p) pres
  exact ⟨report.1,report.2,Orientation.first_correct (P := p) pres⟩

theorem Layouts.reports (h : Layouts M false A g) : Reports M A := h.tapes.reports

theorem Orders.reports (h : Orders M false A g) : Reports M A := h.guides.tapes.reports

end
end HasseJump.Clique.Search.Exterior
