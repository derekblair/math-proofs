import MathProofs.HasseJump.ExpressionProbeSpace
import MathProofs.HasseJump.ExpressionProbeIterate
import MathProofs.HasseJump.ExpressionProbeRankCertificate

/-! # A polynomial terminal service suffices for both Hasse readings

The service takes two lists of vertex names. It does not receive a
palette, expression, ordering or decomposition. Its computational
hypothesis includes the cost of returning both sets of tests.
-/

namespace HasseJump.Clique.Search.Probe.Numeric
open HasseTreedepth Param Slots.Syntax Exterior
open Profiles (width)

variable {M : CostModel} {ask : Finder} {f : Service}

private theorem overhead_poly (M : CostModel) : PolyIn overhead csize := by
  have n : PTS M fun p : Poset => p.code.N := pts_posetCode.comp pts_N
  have square := n.2.mul n.2
  have e : PolyIn (fun p : Poset => extra p.code.N) csize := by
    simpa only [extra,pow_two,csize_nat] using
      (((PolyIn.const 4).mul square).add (PolyIn.const 6))
  have t : PolyIn ticks csize := (pts_ticks (M := M)).2.mono fun _ => by simp
  have init := (pts_seed (M := M)).2
  exact (PolyIn.self.add (init.add (t.mul e))).add (PolyIn.const 1)

theorem fast_order (ok : Correct ask) (impl : Implements f ask) (cost : PTS M f)
    (d : Bool) (A : Poset → Prop) : Fast M d A (order ask) := by
  have exp : Parts.ByPalette d A (fun p => limit (width false p)) := by
    refine ⟨limit,0,fun p _ => ?_⟩
    rw [pow_zero,mul_one]
    have le : width false p ≤ width d p := by
      cases d
      · exact le_rfl
      · exact (width_comparison p).1
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have base := ((Parts.vertices_bound d A).poly polyIn_csize_posets).poly (overhead_poly M)
  have run : Fast M d A (final f) :=
    iterate_fast (f := tick f) (tick_time cost) pts_seed pts_ticks (exp.add base)
      (fun p _ _ hj => bill_le ok impl p hj)
  have eq : order ask = fun p => (final f p).2 := by
    funext p
    rw [final_eq ok impl]
  rw [eq]
  exact run.post PTS.snd

def Polynomial (M : CostModel) :=
  ∃ (ask : Finder) (f : Service), Correct ask ∧ Implements f ask ∧ PTS M f

theorem discovery (h : Polynomial M) (d : Bool) :
    Orders M d (fun _ => True) (budget d) ∧ Tapes M d (fun _ => True) (budget d) := by
  obtain ⟨_,_,ok,impl,cost⟩ := h
  have gen := orders ok (fast_order ok impl cost d (fun _ => True))
  exact ⟨gen,gen.guides.tapes⟩

theorem reports (h : Polynomial M) : Reports M (fun _ => True) :=
  (discovery h false).1.reports

end HasseJump.Clique.Search.Probe.Numeric
