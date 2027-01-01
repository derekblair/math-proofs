import MathProofs.DyadicRank.StoredSinkWrapped

/-! Count the links traversed by register occurrences through
composed collision maps. Include zero shifts, as well as the port
of the return copy. The count excludes forming a field net's own
input maps and generating the leaf formulas. -/
noncomputable section
namespace DyadicRank.StoredSink.Links
open Tape (Code Formula)
open Tape.Formula (File)
open StoredBuild.Block (move moveGate)
open StoredJet (Program Site)
open StoredBind (Aux fill)
variable {I J : Type} {n m p k d e : ℕ}

theorem append (ps qs : Code I) : labels (ps ++ qs) = labels ps + labels qs := by
  induction ps with
  | nil => exact (Nat.zero_add _).symm
  | cons op ps ih =>
    obtain ⟨j,g⟩ := op
    rw [List.cons_append,labels,labels,ih,Nat.add_assoc]

theorem route (f : I → J) (ps : Code I) : labels (move f ps) = labels ps := by
  induction ps with
  | nil => rfl
  | cons op ps ih =>
    obtain ⟨j,g⟩ := op
    change labels ((f j,moveGate f g)::move f ps) = _
    have h : ports (moveGate f g) = ports g := by cases g <;> rfl
    rw [labels,labels,h,ih]

theorem init (f : Aux m → Formula I) (xs : List (Aux m)) (ps : Code (File I k)) :
    labels ps ≤ labels (fill k f xs ps) := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [fill,StoredSynth.emitTo_eq,append]
    exact ih.trans (Nat.le_add_left _ _)

abbrev Counted (n p : ℕ) := Program n p × ℕ

def Bound (d : ℕ) (v : Counted n p) := v.2 ≤ d * labels v.1.code

def call (h : ℕ) (P : Program m p) (f : Site m p → Formula (Site n p)) : Counted n p :=
  (StoredPad.call h P f,labels P.code + 1)

theorem call_bound (h : ℕ) (P : Program m p) (f : Site m p → Formula (Site n p)) :
    Bound 1 (call h P f) := by
  simp only [Bound,call,StoredPad.call,Nat.one_mul]
  refine le_trans ?_ (init _ _ _)
  rw [append,route]
  exact Nat.add_le_add_left (by simp [StoredPad.copyOut,labels,ports]) _

def plus (x y : Counted n p) : Counted n p :=
  (StoredPad.plus x.1 y.1,x.2+y.2+labels x.1.code+labels y.1.code)

def minus (x : Counted n p) : Counted n p :=
  (StoredPad.minus x.1,x.2+labels x.1.code)

theorem Bound.raise {v : Counted n p} (h : Bound d v) (he : d ≤ e) : Bound e v :=
  h.trans (Nat.mul_le_mul_right _ he)

theorem Bound.plus {x y : Counted n p} (hx : Bound d x) (hy : Bound d y) :
    Bound (d+1) (plus x y) := by
  simp only [Bound,Links.plus,StoredPad.plus,append,route] at *
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
  omega

theorem Bound.minus {x : Counted n p} (hx : Bound d x) :
    Bound (d+1) (minus x) := by
  simp only [Bound,Links.minus,StoredPad.minus,append,route] at *
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_right hx _

end DyadicRank.StoredSink.Links
