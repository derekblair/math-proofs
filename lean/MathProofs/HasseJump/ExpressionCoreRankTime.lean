import MathProofs.HasseJump.ExpressionCoreRankSearch
import MathProofs.HasseJump.ExpressionCoreRankCost
import MathProofs.HasseJump.ExpressionLocalDirectory

/-! # Cost at the true optimum and a criterion for writing the directory -/

namespace HasseJump.Clique.Search.Cores.Traces
open HasseTreedepth Param Slots.Syntax
open Exterior (volume trial Tapes Fast)
open Parts (ByPalette vertices_bound)
open Profiles (width)
open Verifier.PacketDepth (list_depth machine)

noncomputable def price (p : Poset) (j : ℕ) := mass p j + volume j

noncomputable def budget (d : Bool) (p : Poset) := price p (width d p) + p.code.N

variable (d : Bool) (M : CostModel)

theorem trial_time :
    Within M (fun q : Request => price q.1 q.2 + csize q)
      (fun q => trial d q.1 (directory q.1 q.2) q.2) := by
  let b := fun q : Request => price q.1 q.2 + csize q
  have start : Within M b (fun q => q) :=
    Within.of_pts PTS.ident (fun _ => Nat.le_add_left _ _)
  have sidesCost : PolyIn fee b := PolyIn.self.mono fun q =>
    Nat.add_le_add_right (Nat.le_add_right _ _) _
  have rows := start.comp directory_time sidesCost
  have pack := start.pair rows
  have tr : Within M (fun z : Request × Cuts.Numeric.Masks => volume z.1.2 + csize z)
      (fun z => trial d z.1.1 z.2 z.1.2) :=
    Exterior.trial_time d PTS.fst.fst' PTS.snd PTS.fst.snd'
  have cap : PolyIn (fun q : Request => volume q.2) b :=
    PolyIn.self.mono fun _ => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  exact pack.comp tr (cap.add pack.2)

theorem first_time : Within M (budget d) (first d) := by
  let b := fun p => price p (width d p) + csize p
  have testCost : Within M (fun q : Request => price q.1 q.2 + csize q)
      (fun q => succeeds d q.1 q.2) :=
    (trial_time d M).post (PTS.lt' (PTS.const 0) (PTS.length' PTS.ident))
  have cap : PolyIn (fun p => price p (first d p)) b := by
    refine PolyIn.self.mono fun p => ?_
    rw [first_eq]
    exact Nat.le_add_right _ _
  have scan : Within M b (first d) :=
    scan_time (ok := succeeds d) (price := price) ((pts_posetCode.comp pts_N).add (PTS.const 1))
      testCost (fun p _ _ le => Nat.add_le_add (mass_mono p le) (Exterior.volume_mono le))
      (fun p => (succeeds_iff d p _).mpr (first_eq d p).ge)
      (fun p => (first_eq d p).le.trans (Profiles.original_spec d p).1) cap
      (fun _ => Nat.le_add_left _ _)
  have start : Within M (budget d) (fun p => p) :=
    Saturated.input_time M fun _ => Nat.le_add_left _ _
  exact start.comp scan ((PolyIn.self.mono fun _ => Nat.le_add_right _ _).add start.2)

theorem optimalList_time : Within M (budget d) (optimalList d) := by
  have start : Within M (budget d) (fun p => p) :=
    Saturated.input_time M fun _ => Nat.le_add_left _ _
  have pair := start.pair (first_time d M)
  have cap : PolyIn (fun p => mass p (first d p)) (budget d) := by
    refine PolyIn.self.mono fun p => ?_
    rw [first_eq]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  exact pair.comp directory_time (cap.add pair.2)

theorem discover_time : Within M (budget d) (discover d) := by
  have start : Within M (budget d) (fun p => p) :=
    Saturated.input_time M fun _ => Nat.le_add_left _ _
  have pair := start.pair (first_time d M)
  have cap : PolyIn (fun p => price p (first d p)) (budget d) := by
    refine PolyIn.self.mono fun p => ?_
    rw [first_eq]
    exact Nat.le_add_right _ _
  have tr := pair.comp (trial_time d M) (cap.add pair.2)
  exact (first_time d M).pair ((start.post (pts_posetCode.comp pts_N)).pair
    (tr.post (PTS.getD' PTS.ident (PTS.const 0) [])))

variable {A : Poset → Prop}

def Few (d : Bool) (A : Poset → Prop) :=
  ByPalette d A (fun p => mass p (width d p))

theorem affordable_budget (h : Few d A) : ByPalette d A (budget d) := by
  have tags : ByPalette d A (fun p => volume (width d p)) :=
    ⟨volume,0,fun _ _ => by rw [pow_zero,mul_one]⟩
  exact (ByPalette.add h tags).add (vertices_bound d A)

theorem exact_of_few (h : Few d A) : Tapes M d A id := by
  obtain ⟨⟨t,run,c⟩,sz⟩ := discover_time d M
  refine ⟨discover d,⟨t,run,(affordable_budget d h).poly (c.add sz)⟩,fun p _ => ?_⟩
  obtain ⟨u,pres,eq,_⟩ := discover_spec d p
  exact ⟨_,le_rfl,u,pres,eq⟩

theorem writer_iff (A : Poset → Prop) :
    (∃ t, treeModel.Runs (optimalList d) t ∧ ByPalette d A t) ↔ Few d A := by
  constructor
  · rintro ⟨t,run,clock⟩
    obtain ⟨a,c,depth⟩ := machine run
    have affine : PolyIn (fun p => a + c * (t p+1)) t :=
      (PolyIn.const a).add ((PolyIn.const c).mul (PolyIn.self.add (PolyIn.const 1)))
    have cap := ((vertices_bound d A).poly polyIn_csize_posets).add (clock.poly affine)
    apply cap.poly
    refine PolyIn.self.mono fun p => ?_
    rw [← optimal_length]
    have bound := (list_depth (optimalList d p)).trans (depth p)
    rw [Nat.add_assoc] at bound
    exact bound
  · intro h
    obtain ⟨t,run,c⟩ := (optimalList_time d treeModel).1
    exact ⟨t,run,(affordable_budget d h).poly c⟩

end HasseJump.Clique.Search.Cores.Traces
