import MathProofs.DyadicRank.MomentTraceVC

/-! Local hypotheses are needed in both directions. They may vary
across the input. The common interface to the writer is a bound
on the number of distinct rows in each directed sibling rectangle. -/
noncomputable section
namespace DyadicRank.MomentTrace
open Finset
variable {V : Type} [DecidableEq V] {d r v : ℕ} {vs : List V}

def onCuts (N : V → List V) (P : Finset (Finset V) → Prop) : ℕ → List V → Prop
  | 0, _ => True
  | d+1, vs =>
    P (rows N (left vs).toFinset (right vs).toFinset) ∧
    P (rows N (right vs).toFinset (left vs).toFinset) ∧
    onCuts N P d (left vs) ∧ onCuts N P d (right vs)

def Width (N : V → List V) (q : ℕ) :=
  onCuts N (fun F => F.card ≤ q)

variable [Fintype V] {N : V → List V}

theorem width_rank (h : bounded (Sparse.host N) r d vs) :
    Width N (2^r) d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    obtain ⟨hx,hy,hl,hr⟩ := Sparse.split_bounds h
    rw [Width,onCuts]
    exact ⟨(MomentTag.count_le _ _ _).trans (Nat.pow_le_pow_right (by decide) hx),
      (MomentTag.count_le _ _ _).trans (Nat.pow_le_pow_right (by decide) hy),ih hl,ih hr⟩

theorem width_vc (h : bounded (Sparse.host N) r d vs)
    (hv : onCuts N (fun F => VC F v) d vs) : Width N (bound r v) d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    obtain ⟨hx,hy,hl,hr⟩ := Sparse.split_bounds h
    rw [onCuts] at hv
    obtain ⟨vx,vy,vl,vr⟩ := hv
    rw [Width,onCuts]
    exact ⟨count_vc _ _ _ hx vx,count_vc _ _ _ hy vy,ih hl vl,ih hr vr⟩

end DyadicRank.MomentTrace
