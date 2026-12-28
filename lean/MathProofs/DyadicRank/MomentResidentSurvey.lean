import MathProofs.DyadicRank.MomentResidentProof
import MathProofs.DyadicRank.MomentPostOverlay

/-! Sample the root before releasing the tape to the solver.
The result carried across that boundary is a single comparison value. -/
noncomputable section
namespace DyadicRank.MomentResident
open MomentWire (Cells sample)
open MomentReuse (Keeps)
open MomentPost (dimensions forks)
open MomentKey (plan books)
open MomentTwin (walkCount)
open Cache.Slots.Deferred.Direct (surveyPins)
open Route (Input)
variable {n : ℕ}

structure Result where
  score : ℕ
  tape : Cells
  moves : ℕ

def block (G : Input n) (p : ℕ) := span (2+p) (walkCount (surveyPins G).1)

def space (o : Order (Fin n)) (G : Input n) (p : ℕ) := (depth o+1)*block G p

def scan (o : Order (Fin n)) (G : Input n) (p : ℕ) (s : Cells) : Result :=
  let t := walkCount (surveyPins G).1
  let z := visit (2+p) t (plan (depth o) o.vertices (books o G)).1 s
  let a := sample (block G p) z.1
  ⟨top (2+p) t a.1,z.1,z.2+a.2⟩

theorem exact_fit (o : Order (Fin n)) (G : Input n) (p m : ℕ) :
    Fits (block G p) (plan (depth o) o.vertices (books o G)).1 m ↔ space o G p ≤ m := by
  rw [fits_iff,(dimensions _ _ _).1,space]

theorem scan_spec (o : Order (Fin n)) (G : Input n) (p : ℕ) {s : Cells}
    (hs : space o G p ≤ s.length) :
    let z := scan o G p s
    z.score = MomentFusion.score o G p ∧ Keeps (space o G p) s z.tape ∧
      z.moves = 6*block G p + (2^depth o-1)*(14*block G p) := by
  let t := walkCount (surveyPins G).1
  let P := (plan (depth o) o.vertices (books o G)).1
  let z := visit (2+p) t P s
  have hk : 1 ≤ 2+p := by omega
  have hf := (exact_fit o G p (space o G p)).mpr le_rfl
  obtain ⟨⟨u,he⟩,ht,hc⟩ := visit_spec t P hk s hf hs
  have ha := MomentWire.sample_image (encode (2+p) t (MomentChoice.table (2+p) t P)) u
  rw [encode_size,← he] at ha
  have hn : forks P + 1 = 2^depth o := (dimensions (depth o) o.vertices (books o G)).2
  have hj : forks P = 2^depth o-1 := by omega
  change sample (block G p) z.1 =
    (encode (2+p) t (MomentChoice.table (2+p) t P),3*block G p) at ha
  change z.2 = 3*block G p + forks P * (14*block G p) at hc
  change top (2+p) t (sample (block G p) z.1).1 = _ ∧
    Keeps (space o G p) s z.1 ∧ z.2+(sample (block G p) z.1).2 = _
  rw [ha,hc,hj]
  exact ⟨top_eq t P hk,ht,by omega⟩

end DyadicRank.MomentResident
