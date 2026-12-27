import MathProofs.HasseJump.DagEmitCost
import MathProofs.HasseJump.SlotExpressionTime

/-! # Constructing the mask limit and charging both tape scans

A numerical request carries only k, n and the original named tape.
The unary value 4^k is computed by repeated multiplication.
-/
namespace HasseJump.Clique.Slots.Syntax.Shortcut
open HasseTreedepth Param
open Compiler (allowance)
variable {M : CostModel}

def budget (q : Source) := csize q + 4^q.1

theorem power_time : Within M budget (fun q : Source => 4^q.1) := by
  have init : PTS M fun q : Source => ((4 : ℕ),q.1) := (PTS.const 4).pair PTS.fst
  have start : Within M budget (fun q : Source => ((4 : ℕ),q.1)) :=
    Within.of_pts init (fun _ => Nat.le_add_right _ _)
  obtain ⟨t,run,bound⟩ := start.1
  obtain ⟨u,g,poly,calcPow,cost⟩ := runs_powF (M := M)
  have base : PolyIn budget budget := PolyIn.self
  have size : PolyIn (fun q : Source => 4^q.1 + 4 + q.1) budget := by
    refine (base.add (PolyIn.const 4)).mono ?_
    intro q
    have h := csize_fst_le q
    rw [csize_nat] at h
    unfold budget
    omega
  have exp : PolyIn (fun q : Source => u (4,q.1)) budget := by
    have p : PolyIn (fun q : Source => u (4,q.1)) (fun q => 4^q.1 + 4 + q.1) :=
      PolyIn.of_poly poly (fun q => cost (4,q.1))
    exact PolyIn.comp (f := id) p size
  refine ⟨⟨_,M.of_eq (M.comp run calcPow) (fun q => (powF_eq 4 q.1).symm),bound.add exp⟩,?_⟩
  refine (base.add (PolyIn.const 1)).mono fun q => ?_
  rw [csize_nat,budget]
  omega

theorem translate_time : Within M budget translate := by
  have input : Within M budget (fun q : Source => q) :=
    Within.of_pts PTS.ident (fun _ => Nat.le_add_right _ _)
  exact (input.pair power_time).post pts_prepare

theorem power_allowance (k d : ℕ) : 4^k ≤ allowance (Dag.width k + d) := by
  let r := Dag.width k + d
  have kr : k ≤ r := by
    have pos : 1 ≤ (4 : ℕ)^k := Nat.one_le_pow _ _ (by decide)
    have mul := Nat.mul_le_mul_left (3*k) pos
    unfold r Dag.width
    omega
  have h : 4^k ≤ (2 : ℕ)^(2*r) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_right (by decide) kr
  have one : 1 ≤ (2*r+1)^(2*r) := Nat.one_le_pow _ _ (by omega)
  exact h.trans ((Nat.le_mul_of_pos_left _ one).trans (Nat.le_add_right _ _))

/-- Feed the translated source to a query with d private colours. -/
theorem prepare_time {A : Type} [Code A] {Q : A → Source}
    (q : PTS M Q) (d : ℕ) :
    Within M (fun a => csize a + allowance (Dag.width (Q a).1+d))
      (fun a => translate (Q a)) := by
  let s := fun a => csize a + allowance (Dag.width (Q a).1+d)
  have start : Within M s Q := Within.of_pts q (fun _ => Nat.le_add_right _ _)
  have extra : PolyIn (fun a => 4^(Q a).1) s :=
    PolyIn.self.mono fun a => (power_allowance (Q a).1 d).trans (Nat.le_add_left _ _)
  exact start.comp translate_time (start.2.add extra)

end HasseJump.Clique.Slots.Syntax.Shortcut
