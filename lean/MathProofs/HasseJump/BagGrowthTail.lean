import MathProofs.HasseJump.BagGrowthProjection
import MathProofs.HasseJump.BagAtomRange

/-! # Removing small budgets and affordable atom tables

For every fixed K only two consecutive widths above K+2 need an
external test. On those questions the budget is the exact previous
width. A large atom alphabet and a large power at this budget are
both required before a question goes to the external test.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Growth
open HasseTreedepth Param Transfer.Traversal

variable (K : ℕ) {M : CostModel}

def ready (q : Input) : Bool :=
  let P := q.val.2.val
  let k := q.val.1
  let a := Atoms.largest P k + 2
  decide (k ≤ K+2) || decide (a ≤ (k+6)^(K+3)) ||
    decide (1 ≤ District.shrink ((P.code.N+2)^(K+3)) a (k+1))

theorem ready_iff (q : Input) :
    ready K q = true ↔
      q.val.1 ≤ K+2 ∨ Atoms.largest q.val.2.val q.val.1 + 2 ≤ (q.val.1+6)^(K+3) ∨
        Atoms.allowance q.val.2.val q.val.1 ≤ (q.val.2.val.code.N+2)^(K+3) := by
  have pos : 0 < (Atoms.largest q.val.2.val q.val.1+2)^(q.val.1+1) :=
    Nat.pow_pos (Nat.succ_pos _)
  simp only [ready,Bool.or_eq_true,decide_eq_true_eq,District.shrink_eq,
    Nat.le_div_iff_mul_le pos,one_mul,Atoms.allowance,or_assoc]

theorem pts_ready : PTS M (ready K) := by
  have p : PTS M fun q : Input => q.val.2.val := pts_question.comp pts_source
  have k : PTS M fun q : Input => q.val.1 := pts_question.fst'
  have a := (Atoms.pts_largest p k).add (PTS.const 2)
  have n := (p.comp pts_posetCode).comp pts_N
  have budget := ((n.add (PTS.const 2)).pow (K+3))
  exact ((PTS.le' k (PTS.const (K+2))).or'
    (PTS.le' a ((k.add (PTS.const 6)).pow (K+3)))).or'
      (PTS.le' (PTS.const 1) (District.pts_shrink budget a (k.add (PTS.const 1))))

def localBit := compareWidth (Atoms.guarded (K+2) (K+3))

theorem local_passes : Passes (Atoms.guarded (K+2) (K+3)) :=
  fun P => (Atoms.guarded_spec _ _ P).1

theorem local_correct (q : Input) (easy : ready K q = true) :
    localBit K q = true ↔ actual q.val.2 ≤ q.val.1 := by
  let P := q.val.2.val
  let k := q.val.1
  let w := treewidth (HasseAdj P.code.rel)
  change decide ((Atoms.guarded (K+2) (K+3) P).2.2.1 ≤ k) = true ↔ w ≤ k
  rw [decide_eq_true_eq]
  refine ⟨fun le => (solutionBit_bounds P (checked (local_passes K) P)).2.2.trans le,?_⟩
  intro yes
  suffices eq : (Atoms.guarded (K+2) (K+3) P).2.2.1 = w from eq.le.trans yes
  by_cases small : k ≤ K+2
  · exact (Atoms.exact_range (K+2) (K+2) P (.inl (yes.trans small))).1
  have floor : k ≤ max 2 w := (window q).2.1
  have eq : k = w := by omega
  have possibilities : Atoms.largest P k + 2 ≤ (k+6)^(K+3) ∨
      Atoms.allowance P k ≤ (P.code.N+2)^(K+3) :=
    ((ready_iff K q).mp easy).resolve_left small
  rw [eq] at possibilities
  rcases possibilities with short | fits
  · exact (Atoms.exact_range (K+2) (K+2) P (.inr (.inr short))).1
  have on : Atoms.active (K+3) P = true := by
    have one : 1 ≤ Q (universeIndex (guess P.code)) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    apply (Atoms.active_iff _ _).mpr
    unfold District.budget
    refine fits.trans (Nat.pow_le_pow_left ?_ _)
    omega
  exact (Atoms.guarded_exact (K+2) (K+3) P (.inl on)).1

theorem local_time :
    ∃ b : ℕ → ℕ, ∃ t, M.Runs (localBit K) t ∧
      PolyIn t (fun q => b q.val.1 + csize q) :=
  comparison_time (local_passes K) (Atoms.fpt_guarded M _ _)

/-- The two size tests constrain only the positive instances.
All negative instances of the consecutive-width problem are allowed. -/
abbrev Covered := {q : Input // actual q.val.2 ≤ q.val.1 → ready K q = true}

instance coveredCode : Code (Covered K) := Code.via Subtype.val Subtype.val_injective

def coveredProblem : ParamProblem where
  I := Covered K
  size := csize
  param q := q.val.val.1
  Yes q := actual q.val.val.2 ≤ q.val.val.1

theorem covered_fpt : FPT M (coveredProblem K) := by
  obtain ⟨b,t,run,cost⟩ := local_time (M := M) K
  have get : PTS M fun q : Covered K => q.val := PTS.ident.recode fun _ => rfl
  obtain ⟨_,pre,hp⟩ := get.1
  let scale := fun q : Covered K => b q.val.val.1 + csize q
  have raw : PolyIn (fun q : Covered K => csize q) scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have charge : PolyIn (fun q : Covered K => t q.val) scale :=
    PolyIn.comp (f := fun q : Covered K => q.val) cost (PolyIn.self (σ := scale))
  refine ⟨fun q => localBit K q.val,?_,_,M.comp pre run,
    budget_bound (p := fun q : Covered K => q.val.val.1) (b := b)
      ((PolyIn.comp (f := id) hp raw).add charge)⟩
  intro q
  change localBit K q.val = true ↔ actual q.val.val.2 ≤ q.val.val.1
  constructor
  · intro yes
    change decide ((Atoms.guarded (K+2) (K+3) q.val.val.2.val).2.2.1 ≤ q.val.val.1) = true at yes
    exact (solutionBit_bounds _ (checked (local_passes K) q.val.val.2.val)).2.2.trans
      (of_decide_eq_true yes)
  · exact fun yes => (local_correct K q.val (q.property yes)).mpr yes

abbrev Hard := {q : Input // ready K q ≠ true}

instance hardCode : Code (Hard K) := Code.via Subtype.val Subtype.val_injective

def tail : ParamProblem where
  I := Hard K
  size := csize
  param q := q.val.val.1
  Yes q := actual q.val.val.2 ≤ q.val.val.1

theorem hard_bounds (q : Hard K) :
    let i := q.val.val.1
    let P := q.val.val.2.val
    K+3 ≤ i ∧ (i+6)^(K+3) < Atoms.largest P i + 2 ∧
      (P.code.N+2)^(K+3) < Atoms.allowance P i := by
  have no := mt (ready_iff K q.val).mpr q.property
  exact ⟨not_le.mp (fun h => no (.inl h)),not_le.mp (fun h => no (.inr (.inl h))),
    not_le.mp (fun h => no (.inr (.inr h)))⟩

theorem consecutive (q : Hard K) :
    let i := q.val.val.1
    let Z := q.val.val.2
    (actual Z = i ∨ actual Z = i+1) ∧
      ∃ (P : ShortOrder) (r : ℕ), i = actual (lifted P r) ∧ Z = lifted P (r+1) := by
  obtain ⟨_,lo,hi⟩ := window q.val
  have high := (hard_bounds K q).1
  obtain ⟨P,r,old,now⟩ := q.val.property
  unfold score at old
  refine ⟨by omega,P,r,?_,now⟩
  omega

end HasseJump.Frontier.Exact.Incidence.Coded.Growth
