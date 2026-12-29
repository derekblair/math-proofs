import MathProofs.DyadicRank.MomentKeyProgram
import MathProofs.DyadicRank.MomentTraceVC

/-! One proper root split already pays for the whole alphabet at
every coordinate. This counts the unpruned program, including
products that vanish after the tests at the leaves. -/
noncomputable section
namespace DyadicRank.MomentObstruction
open Finset
open Tape.Formula (gather size_gather)
open MomentShore (colors slates build)
open Sieve.Pinned (Role)
variable {I J V : Type}

theorem gather_length (s : Finset V) (f : V → Tape.Formula J) :
    s.card ≤ (gather s f).size := by
  rw [size_gather]
  calc
    s.card = ∑ _x ∈ s, (1:ℕ) := by simp
    _ ≤ ∑ x ∈ s, ((f x).size + 1) := sum_le_sum fun _ _ => Nat.succ_pos _
    _ ≤ _ := Nat.le_add_left _ _

theorem member_length {s : Finset V} {x : V} (hx : x ∈ s) (f : V → Tape.Formula J) :
    (f x).size ≤ (gather s f).size := by
  rw [size_gather]
  calc
    _ ≤ (f x).size + 1 := Nat.le_succ _
    _ ≤ ∑ y ∈ s, ((f y).size + 1) := single_le_sum (fun _ _ => Nat.zero_le _) hx
    _ ≤ _ := Nat.le_add_left _ _

variable [DecidableEq V]

def alphabet (N : V → List V) (s t : Finset V) :=
  insert ∅ (MomentTrace.rows N s t ∪ MomentTrace.rows N t s)

variable [DecidableEq I] [Fintype I]

theorem full_slates (N : V → List V) (s t : Finset V) {B C : Finset I}
    (hb : B ≠ ∅) (hc : C ≠ ∅) (hu : B ∪ C = univ) :
    (slates N s t B C).card = (alphabet N s t).card ^ Fintype.card I := by
  rw [slates,card_image_of_injective]
  · simp only [card_univ,Fintype.card_fun,Fintype.card_coe,colors,ite_eq_right (not_or.mpr ⟨hb,hc⟩),
      alphabet,MomentTrace.rows]
  · intro a b he
    funext i
    have hi : i ∈ B ∪ C := by rw [hu]; exact mem_univ _
    exact Subtype.ext (by simpa only [ite_eq_left hi] using congrFun he i)

set_option maxHeartbeats 800000 in
theorem root_split (N : V → List V) (E : I → I → Prop) (vs : List V)
    (d : ℕ) (M : I → V → Prop) {B : Finset I}
    (hb : B ≠ ∅) (hc : univ \ B ≠ ∅) :
    (alphabet N (left vs).toFinset (right vs).toFinset).card ^ Fintype.card I ≤
      (build N E (d+1) vs univ M).size := by
  have hu : (univ : Finset I) ≠ ∅ := by
    obtain ⟨i,_⟩ := nonempty_iff_ne_empty.mpr hb
    exact nonempty_iff_ne_empty.mp ⟨i,mem_univ _⟩
  rw [build,ite_eq_right hu]
  refine le_trans ?_ (member_length (mem_powerset.mpr (subset_univ B)) _)
  refine le_trans ?_ (gather_length _ _)
  exact (full_slates N _ _ hb hc (MomentShore.partition (subset_univ B)).1).ge

theorem root_length {n : ℕ} (o : Order (Fin n)) (N : Route.Input n) (p : ℕ) (hn : 2 ≤ n) :
    (alphabet N (left o.vertices).toFinset (right o.vertices).toFinset).card ^ (2+p) ≤
      (MomentKey.program o N p).expr.size := by
  have hd : depth o ≠ 0 := by
    intro h
    have ht : o.vertices.length ≤ 2^depth o := Nat.le_pow_clog (by decide) _
    rw [h,pow_zero,Arena.length_eq] at ht
    omega
  let B : Finset (Role p) := {.inl false}
  have hb : B ≠ ∅ := nonempty_iff_ne_empty.mp ⟨.inl false,mem_singleton_self _⟩
  have hc : univ \ B ≠ ∅ := nonempty_iff_ne_empty.mp ⟨.inl true,by simp [B]⟩
  rw [MomentKey.length_eq,MomentShore.program,ite_eq_right (show n ≠ 0 by omega),MomentShore.formula]
  cases he : depth o with
  | zero => exact (hd he).elim
  | succ d =>
    simpa only [Role,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin] using
      root_split N (MomentShore.need p) o.vertices d (fun _ _ => True) hb hc

end DyadicRank.MomentObstruction
