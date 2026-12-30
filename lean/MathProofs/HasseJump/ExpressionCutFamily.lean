import MathProofs.HasseJump.ExpressionCutLocalTime
import MathProofs.HasseJump.ExpressionAssemblyWriter
import Mathlib.Data.Nat.Log

/-! # Families admitting a single exponential in local diversity

Measure the full list of masks for a largest local quotient. The
necessity direction is for writing that list on the tree machine.
-/

namespace HasseJump.Clique.Search.Cuts.Local
open HasseTreedepth Param
open Profiles (width)
open Parts (ByPalette vertices_bound)
open Verifier.PacketDepth (list_depth machine)

def Fits (d : Bool) (F : Poset → Prop) :=
  ∃ (g : ℕ → ℕ) (e : ℕ), ∀ p, F p →
    Two.size p ≤ g (width d p) + Nat.log 2 (p.code.N+1) * e

variable {d : Bool} {F : Poset → Prop}

theorem fits_iff : Fits d F ↔ ByPalette d F budget := by
  constructor
  · rintro ⟨g,e,h⟩
    have bound : ByPalette d F (fun p => 2^Two.size p) := by
      refine ⟨fun k => 2^g k,e,fun p hp => ?_⟩
      refine (Nat.pow_le_pow_right (by decide : 0 < 2) (h p hp)).trans ?_
      rw [pow_add,pow_mul]
      exact Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)) _)
    exact bound.add (vertices_bound d F)
  · rintro ⟨g,e,h⟩
    refine ⟨fun k => g k+e,e,fun p hp => ?_⟩
    have cap : 2^Two.size p ≤ g (width d p) * (p.code.N+1)^e :=
      (Nat.le_add_right _ p.code.N).trans (h p hp)
    have l : g (width d p) ≤ 2^g (width d p) :=
      (show g (width d p) < 2^g (width d p) from Nat.lt_two_pow_self).le
    have r := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p.code.N+1)).le
    have cmp := cap.trans (Nat.mul_le_mul l (Nat.pow_le_pow_left r e))
    rw [← pow_mul,← pow_add] at cmp
    have le : Two.size p ≤ g (width d p) + (Nat.log 2 (p.code.N+1)+1)*e := by
      by_contra! lt
      exact (Nat.pow_lt_pow_right (by decide : 1 < 2) lt).not_ge cmp
    rw [Nat.add_mul,one_mul] at le
    dsimp only
    omega

theorem by_palette (M : CostModel) (h : Fits d F) :
    ∃ t, M.Runs (bounds d) t ∧ ByPalette d F (fun p => t p + csize (bounds d p)) := by
  obtain ⟨⟨t,run,a⟩,b⟩ := time M d
  exact ⟨t,run,(fits_iff.mp h).poly (a.add b)⟩

def masks (p : Poset) := Numeric.bank (Two.size p)

theorem length (p : Poset) : (masks p).length = 3^Two.size p := by
  rw [masks,Numeric.bank,List.length_map,Frontier.assignments_length,List.length_range]

theorem masks_time (M : CostModel) :
    ∃ t, M.Runs masks t ∧ PolyIn t budget := by
  have padded : PTS M fun q : Frontier.PowerPad (fun _ : Poset => 3) Two.size => masks q.val.1 := by
    have v : PTS M fun q : Frontier.PowerPad (fun _ : Poset => 3) Two.size => q.val :=
      PTS.ident.recode fun _ => rfl
    have pow : PolyIn (fun q : Frontier.PowerPad (fun _ : Poset => 3) Two.size =>
        3^Two.size q.val.1) csize :=
      v.snd'.2.mono fun q => q.property.trans (by rw [csize_nat]; exact Nat.le_succ _)
    have keys := Frontier.pts_assignments (PTS.range' (v.fst'.comp Two.pts_size))
      (by simpa only [List.length_range] using pow)
    exact PTS.map₂ (F := fun _ (z : List ℕ × List ℕ) => z.1) keys PTS.snd.fst'
  obtain ⟨t,run,cost⟩ := Frontier.unpadPower (M := M) (f := masks) (PTS.const 3) Two.pts_size padded
  have n : PolyIn (fun p : Poset => p.code.N) budget := PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have pow : PolyIn (fun p => 2^Two.size p) budget := PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have a : PolyIn (fun p => 3^Two.size p) budget := by
    refine (pow.mul pow).mono fun p => ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide : 3 ≤ 2*2) _
  exact ⟨t,run,PolyIn.comp (f := fun p : Poset => p) cost
    (a.add (PolyIn.comp (f := fun p : Poset => p) polyIn_csize_posets n))⟩

theorem writer_iff (d : Bool) (F : Poset → Prop) :
    (∃ t, treeModel.Runs masks t ∧ ByPalette d F t) ↔ Fits d F := by
  rw [fits_iff]
  constructor
  · rintro ⟨t,run,time⟩
    obtain ⟨a,c,depth⟩ := machine run
    have affine : PolyIn (fun p => a + c * (t p+1)) t :=
      (PolyIn.const a).add ((PolyIn.const c).mul (PolyIn.self.add (PolyIn.const 1)))
    have power : ByPalette d F (fun p => 2^Two.size p) := by
      obtain ⟨g,e,le⟩ := ((vertices_bound d F).poly polyIn_csize_posets).add (time.poly affine)
      refine ⟨g,e,fun p hp => ?_⟩
      have b := (list_depth (masks p)).trans (depth p)
      rw [length,Nat.add_assoc] at b
      exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans (b.trans (le p hp))
    exact power.add (vertices_bound d F)
  · intro h
    obtain ⟨t,run,charge⟩ := masks_time treeModel
    exact ⟨t,run,h.poly charge⟩

end HasseJump.Clique.Search.Cuts.Local
