import MathProofs.DyadicRank.MomentChoiceWidth
import MathProofs.DyadicRank.MomentTwinSurvey

/-! The plan and the survey are paid on both branches. In particular
a walk choice incurs no sizing of the keyed syntax. -/
noncomputable section
namespace DyadicRank.MomentChoice
open Batch (bits)
open MomentKey (Plan plan books setupCost planLimit)
open MomentTwin (walkCount counted)
open MomentLocal (root)
open Cache.Slots.Deferred.Direct (surveyPins)
open Sieve.Pinned (walks)
open Route (Input)
variable {n : ℕ}

def nodes : Plan n → ℕ
  | .tip _ => 1
  | .fork _ _ l r => nodes l + nodes r + 1

theorem nodes_eq (d : ℕ) (vs : List (Fin n)) (P : ℕ → MomentKey.Book n) :
    nodes (plan d vs P).1 + 1 = 2*2^d := by
  induction d generalizing vs P with
  | zero => rfl
  | succ d ih =>
    have hl := ih (left vs) (fun j => P (j+1))
    have hr := ih (right vs) (fun j => P (j+1))
    simp only [plan,nodes,pow_succ 2 d]
    omega

def rate (h k : ℕ) :=
  let b := width h k
  (k+1)*(2*(b+1)*(2*b+1)) + 10*Cache.Slots.transfer (h+bits (k+1)+3) b + 12*(b+1)

def survey (o : Order (Fin n)) (N : Input n) (p : ℕ) :=
  let h := bits n
  let v := surveyPins N
  let t := walkCount v.1
  let a := plan (depth o) o.vertices (books o N)
  let u := (table (2+p) t a.1)[2+p]!
  let cost := v.2 + (MomentLevel.directory o N).2 + setupCost n h (depth o) a.2 +
    (nodes a.1*(3+p)+(n+1))*rate h (2+p)
  (decide (u = t),cost)

theorem choose_iff (o : Order (Fin n)) (N : Input n) (p : ℕ) :
    (survey o N p).1 = true ↔ walks N ≤ root o N p := by
  change decide (measure o N p (walkCount (surveyPins N).1) = walkCount (surveyPins N).1) =
    true ↔ _
  rw [decide_eq_true_eq,counted,measure_eq]
  omega

def price (n e h p : ℕ) :=
  MomentWidth.survey n e h + MomentLevel.charge n e h + setupCost n h h (planLimit n h) +
    (4*(n+1)*(3+p)+(n+1))*rate h (2+p)

theorem survey_bound (o : Order (Fin n)) (N : Input n) (p : ℕ) :
    (survey o N p).2 ≤ price n (Arena.entries N) (bits n) p := by
  have ht := nodes_eq (depth o) o.vertices (books o N)
  have hn : nodes (plan (depth o) o.vertices (books o N)).1 ≤ 4*(n+1) := by
    have := MomentShore.tree_rows o
    omega
  have hs := MomentTwin.survey_le (N := N) (le_refl (Arena.entries N))
  have hd := MomentLevel.directory_cost o N
  have hh := MomentLevel.level_le o
  have hp := MomentKey.plan_bound o (books o N)
  dsimp only [survey,price,setupCost]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hs hd)
    (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _) hp)))
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _))

end DyadicRank.MomentChoice
