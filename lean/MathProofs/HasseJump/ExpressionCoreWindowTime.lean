import MathProofs.HasseJump.ExpressionCoreWindows
import MathProofs.HasseJump.PowerTime

/-! # Charging the two ends of a support independently -/

namespace HasseJump.Clique.Search.Cores
open HasseTreedepth Param Slots.Syntax Frontier
open Exterior (Fast fast_input)
open Profiles (width)
open Parts (ByPalette)
open Probe.Table (improved)
open Cuts.Numeric (Masks)

variable {M : CostModel} {A : Type} [Code A] {B I J : A → ℕ} {X : A → List ℕ}

theorem fringe_bound (b : ℕ) (xs : List ℕ) (ij : ℕ × ℕ) :
    2^(fringe b xs ij).length ≤ b+1 := by
  rw [fringe]
  cases h : affordable b ij.2 with
  | false => exact Nat.succ_le_succ (Nat.zero_le _)
  | true =>
    rw [Bool.cond_true,List.length_take]
    exact Nat.le_succ_of_le ((Nat.pow_le_pow_right (by decide) (min_le_left _ _)).trans
      ((affordable_iff _ _).mp h))

theorem pts_candidates (b : PTS M B) (xs : PTS M X) (i : PTS M I) (j : PTS M J) :
    PTS M fun a => candidates (B a) (X a) (I a,J a) := by
  have drop : PTS M fun a => (X a).drop (I a) := by
    refine (pts_reverse (pts_prefix (pts_reverse xs) ((PTS.length' xs).sub i))).of_eq fun a => ?_
    rw [← List.reverse_drop,List.reverse_reverse]
  have sectionRows : PTS M fun a => fringe (B a) (X a) (I a,J a) :=
    PTS.cond' (PTS.le' (PTS.const 1) (Exact.District.pts_shrink b (PTS.const 2) j))
      (pts_prefix drop j) (PTS.const [])
  have fee : PolyIn (fun a => 2^(fringe (B a) (X a) (I a,J a)).length) csize :=
    b.2.mono fun a => (fringe_bound _ _ _).trans (by rw [csize_nat])
  exact PTS.map₂ (F := fun a w => (X a).take (I a) ++ w)
    (Probe.Numeric.pts_masks sectionRows fee) (PTS.append' (pts_up (pts_prefix xs i)) PTS.snd)

theorem pts_prefixes (b : PTS M B) (xs : PTS M X) :
    PTS M fun a => prefixes (B a) (X a) := by
  have ends := PTS.range' ((PTS.length' xs).add (PTS.const 1))
  exact PTS.flatMap₂ (F := fun a => candidates (B a) (X a)) (PTS.product' ends ends)
    (pts_candidates (pts_up b) (pts_up xs) PTS.snd.fst' PTS.snd.snd')

theorem pts_windows {N : A → ℕ} (n : PTS M N) (b : PTS M B) (xs : PTS M X) :
    PTS M fun a => windows (N a) (B a) (X a) := by
  have F := pts_prefixes b xs
  exact PTS.map₂ (F := fun a (lr : List ℕ × List ℕ) =>
    listing (List.range (N a)) (lr.2.toFinset \ lr.1.toFinset)) (PTS.product' F F)
    (pts_difference (pts_up (PTS.range' n)) PTS.snd.snd' PTS.snd.fst')

variable (d : Bool) (e : ℕ)

def square (p : Poset) := (improved d p).1 * (improved d p).1

def allowance (p : Poset) := 2^square d p * (p.code.N+1)^e

theorem square_time (M : CostModel) :
    Fast M d (fun _ => True) (fun p => (2^square d p : ℕ)) := by
  let Q := fun p : Poset => (square d p,())
  have pack : Fast M d (fun _ => True) Q := by
    have step : PTS M fun s : Source => (s.1*s.1,()) :=
      (PTS.fst.mul PTS.fst).pair (PTS.const ())
    exact (Probe.Table.improved_time M d).post step
  have cap : ByPalette d (fun _ => True) (fun p => 2^square d p) := by
    refine ⟨fun k => 2^(Probe.budget d k * Probe.budget d k),0,fun p _ => ?_⟩
    rw [pow_zero,mul_one]
    have le := ((Probe.Table.improved_bounds d p).2.trans
      (min_le_left _ _)).trans (Probe.budget_le d p)
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul le le)
  obtain ⟨t,run,fee⟩ := pack
  have size : ByPalette d (fun _ => True) (charge (fun k => 2^k) ∘ Q) :=
    (fee.poly (PolyIn.self.mono fun _ => Nat.le_add_left _ _)).add cap
  have clock : ByPalette d (fun _ => True) t :=
    fee.poly (PolyIn.self.mono fun _ => Nat.le_add_right _ _)
  obtain ⟨⟨u,exec,c⟩,z⟩ := power_within (M := M) (A := Unit) 2
  have after := size.poly (PolyIn.comp (f := Q) (c.add z) PolyIn.self)
  have result := M.comp run exec
  refine ⟨_,result,(clock.add after).poly (PolyIn.self.mono ?_)⟩
  intro p
  exact (Nat.add_assoc (t p) (u (Q p)) (csize (2^square d p : ℕ))).le

theorem allowance_time (M : CostModel) : Fast M d (fun _ => True) (allowance d e) := by
  have build : PTS M fun q : ℕ × Poset => q.1 * (q.2.code.N+1)^e :=
    PTS.fst.mul ((((PTS.snd.comp pts_posetCode).comp pts_N).add (PTS.const 1)).pow e)
  exact ((square_time d M).pair (fast_input M d (fun _ => True))).post build

def patches (xs : Poset → List ℕ) (p : Poset) :=
  windows p.code.N (allowance d e p) (xs p)

theorem patches_time {xs : Poset → List ℕ} (h : Fast M d (fun _ => True) xs) :
    Fast M d (fun _ => True) (patches d e xs) := by
  have f : PTS M fun q : Poset × ℕ × List ℕ => windows q.1.code.N q.2.1 q.2.2 :=
    pts_windows ((PTS.fst.comp pts_posetCode).comp pts_N) PTS.snd.fst' PTS.snd.snd'
  exact ((fast_input M d (fun _ => True)).pair ((allowance_time d e M).pair h)).post f

end HasseJump.Clique.Search.Cores
