import MathProofs.DyadicRank.StoredWordReplay

/-! A final scan on the retained rows yields one shared transcript.
Its column count is paid once before projecting all the target rows. -/
noncomputable section
namespace DyadicRank.StoredWord
open Finset
open StoredPivot (mat Step)
variable {I J L : Type} {b q : ℕ} [Fact q.Prime]

theorem binary [LinearOrder J] (q : ℕ) [Fact q.Prime] (R : I → Finset J) :
    mat ℕ R = Bits.words (mat (ZMod q) R) := by
  ext x y
  by_cases h : y ∈ R x <;>
    simp [mat,Bits.words,h,ZMod.val_one'' (Fact.out : q.Prime).ne_one]

variable [Fintype I]

def targets [Fintype L] (b q : ℕ) (A : Matrix L J ℕ) (V : Matrix I J ℕ)
    (w : List (Step L J ℕ)) :=
  let a := fun x => replay b q A (V.row x) w 0
  (Matrix.of fun x i => (a x).1 i, ∑ x, (a x).2)

theorem targets_spec [Fintype L] (hq : q ≤ 2^b) (A : Matrix L J (ZMod q))
    (V : Matrix I J (ZMod q)) (w : List (Step L J (ZMod q))) :
    targets b q (Bits.words A) (Bits.words V) (w.map record) =
      (Bits.words (Matrix.of fun x => StoredPivot.replay A (V.row x) w 0),
        Fintype.card I * (w.length * correction b (Fintype.card L))) := by
  have hz : digits (0 : L → ZMod q) = 0 := by funext i; exact ZMod.val_zero
  have h (x : I) := replay_spec hq A (V.row x) w 0
  have he (x : I) : replay b q (Bits.words A) ((Bits.words V).row x) (w.map record) 0 =
      (digits (StoredPivot.replay A (V.row x) w 0),w.length * correction b (Fintype.card L)) := by
    exact (congrArg (replay b q (Bits.words A) (digits (V.row x)) (w.map record)) hz.symm).trans (h x)
  simp only [targets,he,sum_const,card_univ,smul_eq_mul]
  rfl

variable [LinearOrder I] [LinearOrder J]

def project (b q : ℕ) (R : I → Finset J) (s : Finset I) :=
  let T := fun i : s => R i.val
  let w := run b q T
  let a := targets b q (mat ℕ T) (mat ℕ R) w.1
  (a.1,w.2+a.2)

theorem project_spec (hq : q ≤ 2^b) (R : I → Finset J) (s : Finset I) :
    (project b q R s).1 = Bits.words (StoredPivot.project (ZMod q) R s) ∧
    (project b q R s).2 ≤ (StoredPivot.batch (ZMod q) R s +
      StoredPivot.replayFee (ZMod q) R s)*rate b := by
  let T := fun i : s => R i.val
  obtain ⟨he,hc⟩ := run_spec hq T
  unfold T at he
  simp only [project,he,binary q,targets_spec hq,Fintype.card_coe,add_mul]
  exact ⟨rfl,Nat.add_le_add hc (rows_le b (Fintype.card I) s.card
    (StoredPivot.run (ZMod q) T).length)⟩

end DyadicRank.StoredWord
