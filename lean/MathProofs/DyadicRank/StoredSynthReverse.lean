import MathProofs.DyadicRank.StoredFastLiteral

/-! A value and unscaled input adjoints at one ordinary point
determine the result at every tangent over that point. Scratch
registers may differ in number between the two programs. -/
namespace DyadicRank.StoredSynth
open Tape Tape.Formula
open StoredJet (Program Site)
variable {I R : Type} [CommRing R] {n p : ℕ}

theorem primal [DecidableEq I] (c : Code I) (x v : I → R) (j : I) :
    (run c (jet x v) j).fst = run c x j := by
  induction c generalizing x v with
  | nil => rfl
  | cons a c ih =>
    obtain ⟨i,g⟩ := a
    simp only [run,update_jet,ih]

def result (P : Program n p) (x : Site n p → R) :=
  run P.code (initial P.k x) (slot (Site n p) P.k 0)

def sample (P : Program n p) (x : Site n p → R) :=
  let y := stacked (slot (Site n p) P.k 0) P.code (initial P.k x)
  (y.1,fun i : Site n p => y.2.1 (.inl i))

theorem sample_spec (P : Program n p) (x v : Site n p → R) :
    (result P (jet x v)).fst = (sample P x).1 ∧
    (result P (jet x v)).snd = dot v (sample P x).2 := by
  have he : initial P.k (jet x v) = jet (initial P.k x) (initial P.k v) := by
    funext i
    cases i <;> apply TrivSqZeroExt.ext <;> simp [initial,jet]
  unfold result sample
  dsimp only
  rw [he,primal,← sweep_correct,(stacked_spec _ _ _).1,(stacked_spec _ _ _).2.1]
  refine ⟨rfl,?_⟩
  unfold dot
  rw [Fintype.sum_sum_type]
  simp [initial]

theorem same (P T : Program n p) :
    (∀ x : Site n p → R, sample P x = sample T x) ↔
    ∀ z : Site n p → DualNumber R, result P z = result T z := by
  constructor
  · intro h z
    let x := fun i => (z i).fst
    let v := fun i => (z i).snd
    have e : z = jet x v := by funext i; rfl
    rw [e]
    apply TrivSqZeroExt.ext
    · rw [(sample_spec P x v).1,(sample_spec T x v).1,h x]
    · rw [(sample_spec P x v).2,(sample_spec T x v).2,h x]
  · intro h x
    refine Prod.ext ?_ (funext fun i => ?_)
    · rw [← (sample_spec P x 0).1,← (sample_spec T x 0).1,h]
    · let v := fun j => if j = i then (1 : R) else 0
      have e := (sample_spec P x v).2.symm.trans
        ((congrArg TrivSqZeroExt.snd (h (jet x v))).trans (sample_spec T x v).2)
      simpa [dot,v,ite_mul] using e

end DyadicRank.StoredSynth
