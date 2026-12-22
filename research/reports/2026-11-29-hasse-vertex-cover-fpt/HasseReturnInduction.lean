import HasseScalarReturn

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines CoMoMRecursiveEvaluator CoMoMActualStep
variable {K : Type} [Fintype K] [DecidableEq K]

/-- A frame invariant can track the sampled matrix, range, multiplicities
and all parked arrays. It is tested after the caller's tag and delimiter
have been pushed. -/
abbrev FrameInv (K : Type) :=
  (r : ℕ) → (K → Alphabet r → ℚ) → (K → ℕ) → (Alphabet r → ℤ) → Store Reg → Prop

def AtDepth (next : Bool → Flow Reg) (w : ℕ) (cost : ℕ → ℕ) (valid : FrameInv K)
    (r : ℕ) : Prop :=
  ∀ D m p s, valid r D m p s → ResumeTrace (handlers next) w (cost r) m r D p s

/-- Prove the local scalar continuation with access to all child traces at
the smaller dimension. The continuation budget includes the cell calls. -/
structure ReturnLaw (next : Bool → Flow Reg) (w : ℕ) (cost : ℕ → ℕ)
    (valid : FrameInv K) : Prop where
  mono : Monotone cost
  ready : ∀ r D m p s, valid r D m p s → CallReady s w p
  range : ∀ r D m p s, valid r D m p s → ∀ i, -2^w ≤ p i ∧ p i < 2^w
  zero : ∀ r D m p s, valid (r+1) D m p s → p (active (Alphabet r)) = 0 →
    valid r (inactiveD D) m (fun i => p (.inl i)) (down s w p)
  scalar : ∀ r D m p s, valid (r+1) D m p s → 0 < p (active (Alphabet r)) →
    valid r (inactiveD D) m (fun i => p (.inl i)) (marked (tagged (down s w p) false))
  resume : ∀ r, AtDepth next w cost valid r →
    ∀ D m p s, valid (r+1) D m p s → 0 < p (active (Alphabet r)) →
    let v := down s w p
    let y := (Exec.point r (inactiveD D) m (fun i => p (.inl i))).num
    ∃ n, descentCost w (cost r) r + 4*w+8+n ≤ cost (r+1) ∧
      Continue next false (stored v false w y) (answerWord v w (Exec.point (r+1) D m p).num) n

variable {next : Bool → Flow Reg} {w r B C : ℕ} {cost : ℕ → ℕ} {valid : FrameInv K}
  {D : K → Alphabet r → ℚ} {p : Alphabet r → ℤ} {m : K → ℕ} {s : Store Reg}

theorem ResumeTrace.mono {k : Bool → Flow Reg} (h : ResumeTrace k w B m r D p s)
    (le : B ≤ C) : ResumeTrace k w C m r D p s := by
  induction r generalizing s with
  | zero => exact True.intro
  | succ r ih =>
    rw [ResumeTrace] at h ⊢
    exact ⟨fun hx => (h.1 hx).mono le, fun hx => ih (h.2 hx)⟩

theorem ReturnLaw.calls (law : ReturnLaw next w cost valid) (d : ℕ) :
    AtDepth next w cost valid d := by
  induction d with
  | zero =>
    intro D m p s _
    exact True.intro
  | succ d ih =>
    intro D m p s h
    rw [ResumeTrace]
    constructor
    · intro hx
      have child := law.scalar d D m p s h hx
      have hp := ih _ _ _ _ child
      have ready := (law.ready _ _ _ _ _ h).downReady
      obtain ⟨n,le,after⟩ := law.resume d ih D m p s h hx
      exact (stored_child false ready (law.range _ _ _ _ _ child) hp after).mono le
    · intro hx
      exact (ih _ _ _ _ (law.zero d D m p s h hx)).mono (law.mono (Nat.le_succ d))

theorem ResumeTrace.root {k : Bool → Flow Reg} (h : ResumeTrace k w B m r D p s)
    (empty : s (work 23) = []) : PositiveTrace (recursive k) w (B+3) m r D p s := by
  induction r generalizing s with
  | zero => exact True.intro
  | succ r ih =>
    rw [ResumeTrace] at h
    rw [PositiveTrace]
    exact ⟨fun hx => recursive_runs empty (h.1 hx),fun hx => ih (h.2 hx) empty⟩

open HasseVertexCoverFPT CoMoMGenericMinors

/-- The two handlers are fixed across inputs. Only the proof invariant and
its depth budget may depend on a particular retained sample. -/
noncomputable def positiveOfReturns (code : Bool → Flow Reg) (time : Input → ℕ) (multiplier : ℕ → ℕ)
    (degree : ℕ) (prim : Nat.Primrec multiplier)
    (bound : ∀ I k, hasCoverAtMost I k →
      time I ≤ multiplier k * ((encodeInput I).length+1)^degree)
    (law : ∀ I j, j < Loop.rounds I → Loop.valid I j = true → Points.order I j ≠ List.nil →
      ∀ t ∈ Reader.retained I, ∀ rest out,
      ∃ (inv : FrameInv (Slot (Points.order I j))) (budget : ℕ → ℕ),
        ReturnLaw code (width I - 1) budget inv ∧
        budget (types (Points.order I j).length) + 3 ≤ time I ∧
        inv (types (Points.order I j).length)
          (perturb (Points.roundD I j) (Points.roundB I j) t) (fun _ => 1)
          (Points.roundP I j) (marked (full (countedRoot I j t rest out)))) :
    PositiveSolver where
  solve := recursive (handlers code)
  time := time
  multiplier := multiplier
  degree := degree
  prim := prim
  bound := bound
  point := by
    intro I j hj hv ho t ht rest out
    obtain ⟨inv,budget,localLaw,le,root⟩ := law I j hj hv ho t ht rest out
    have h := localLaw.calls _ _ _ _ _ root
    have hb := h.mono (show budget (types (Points.order I j).length) ≤ time I - 3 by omega)
    have eq : time I = time I - 3 + 3 := by omega
    rw [eq]
    exact hb.root rfl

end HasseCounting.Stack.SampleSweep
