import MathProofs.DyadicRank.MomentTwinSurvey
import MathProofs.DyadicRank.MomentTwinCharge

/-! Both branches use the same output layout and the same signed
weights. The volume comparison chooses a branch before either solver
constructs its jobs. No rank or real exponent is needed for selection. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Batch (bits)
open Cache (readInts)
open Cache.Slots.Deferred.Direct (writeTemplate writeTemplate_spec)
open MomentPrune (prune loopless entry_eq selected)
open MomentTail (basePrice base_rows walkPrice)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

def Maps.score (C : Maps n) (B U : Input n) :=
  if C.choose B U then C.volume else walks U

theorem Maps.score_le (C : Maps n) (B U : Input n) : C.score B U ≤ walks U := by
  unfold Maps.score
  split
  · rename_i h
    exact ((C.choose_iff B U).mp h).2
  · exact le_rfl

theorem Maps.score_eq (C : Maps n) {B : Input n} (U : Input n) (h : C.Valid B) :
    C.score B U = min C.volume (walks U) := by
  by_cases hv : C.volume ≤ walks U
  · rw [Maps.score,ite_eq_left ((C.choose_iff B U).mpr ⟨h,hv⟩),min_eq_left hv]
  · rw [Maps.score,ite_eq_right (fun he : C.choose B U = true => hv ((C.choose_iff B U).mp he).2),min_eq_right (le_of_not_ge hv)]

def Maps.solve (C : Maps n) (B U : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  if C.choose B U then (C.plan B).write M w old else writeTemplate PrimeTable.framedTree U M w old

def both (n e h u p v : ℕ) :=
  basePrice n e h u p + fixed n h u p + v*(walkPrice h u p + rate h u p)

theorem pruned_bound (N : Input n) (M : ℕ) (hp : 0 < p) (s : MomentPrune.Masks n) :
    MomentTail.charge (prune s N) M p ≤
      basePrice n (Arena.entries N) (bits n) (bits M) p + walks (prune s N)*walkPrice (bits n) (bits M) p := by
  refine (MomentTail.charge_bound _ _ hp).trans (Nat.add_le_add_right ?_ _)
  rw [base_rows,base_rows]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (MomentPrune.entries_le s N)) _) _

set_option maxHeartbeats 1200000 in
theorem Maps.solve_spec (C : Maps n) (N : Input n) (D : Fin n → Bool)
    (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (old : InitialBank (WordSieve.bound n M p)) :
    let B := augment N D
    let U := prune (selected N M w) N
    let y := C.solve B U M w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧ y.1.size = (2+p)*n ∧
      y.2 ≤ both n (Arena.entries N) (bits n) (bits M) p (C.score B U) := by
  intro B U
  dsimp only [Maps.solve,Maps.score,both]
  split
  · rename_i hc
    have hv := ((C.choose_iff B U).mp hc).1
    have hs : (C.plan B).Sound N := Maps.sound (N := N) (D := D) hv
    obtain ⟨he,hl,hf⟩ := hs.write_spec o hn M w hm hw old
    have hz := hf.trans ((C.plan B).charge_bound M p)
    rw [C.volume_eq] at hz
    exact ⟨he,hl,hz.trans (Nat.add_le_add (Nat.le_add_left _ _)
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))⟩
  · obtain ⟨he,hl,hf⟩ := writeTemplate_spec PrimeTable.framedTree o U (loopless (selected N M w) hn)
      M w hm hw old
    have hu : Pinned.entry U w = Pinned.entry N w := entry_eq N hw
    rw [hu] at he
    have hz := hf.trans (pruned_bound N M hp (selected N M w))
    exact ⟨he,hl,hz.trans (Nat.add_le_add (Nat.le_add_right _ _)
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))⟩

end DyadicRank.MomentTwin
