import URMCutScan
import URMCutUnion

namespace URMForestLift.Reduction.Cut
open Numbering Piece
variable {B I V J U : Type}

/-- A threshold outside the image of a score embedding can still be
tested by taking the minimum original score of a nonempty walk. -/
theorem pull_threshold (N : Net I V) (f : Score → Score) (t : Score)
    {x y : V} (h : Path N.pair (fun i => N.used i ∧ t ≤ f (N.score i)) x y) :
    x = y ∨ ∃ b, t ≤ f b ∧ reaches N b x y := by
  induction h with
  | refl => exact .inl rfl
  | tail _ step ih =>
    obtain ⟨i,⟨hi,ge⟩,dir⟩ := step
    right
    rcases ih with rfl|⟨b,hb,walk⟩
    · exact ⟨_,ge,.single ⟨i,⟨hi,le_rfl⟩,dir⟩⟩
    rcases le_total b (N.score i) with le|le
    · exact ⟨_,hb,.tail walk ⟨i,⟨hi,le⟩,dir⟩⟩
    · refine ⟨_,ge,.tail ?_ ⟨i,⟨hi,le_rfl⟩,dir⟩⟩
      exact transport id (fun j hj => direct j ⟨hj.1,le.trans hj.2⟩) walk

def rescore (N : Net I V) (f : Score → Score) : Net I V :=
  ⟨N.pair,f ∘ N.score,N.used⟩

theorem lift_reach (N : Net I V) (p : B → V) (M : Net J U) (q : B → U)
    (same : cuts N p = cuts M q) (inj : Function.Injective p) {f : Score → Score} (mono : Monotone f)
    (t : Score) (x y : B) (h : reaches (rescore N f) t (p x) (p y)) :
    reaches (rescore M f) t (q x) (q y) := by
  rcases pull_threshold N f t h with eq|⟨b,ge,path⟩
  · rw [inj eq] <;> exact .refl
  · exact transport id (fun j hj => direct j ⟨hj.1,ge.trans (mono hj.2)⟩)
      (((cuts_eq ..).mp same b x y).mp path)

theorem move_cuts (N : Net I V) (p : B → V) (M : Net J U) (q : B → U)
    (same : cuts N p = cuts M q) (inj : Function.Injective p)
    (other : Function.Injective q) {f : Score → Score} (mono : Monotone f) :
    cuts (rescore N f) p = cuts (rescore M f) q :=
  (cuts_eq ..).mpr fun t x y =>
    ⟨lift_reach N p M q same inj mono t x y,lift_reach M q N p same.symm other mono t x y⟩

theorem move_safe [Finite I] (N : Net I V) (φ : ℚ ↪o ℚ) (ok : Cut.Safe N) :
    Cut.Safe (rescore N (move φ)) := by
  intro t sel
  apply (free_iff _ _).mpr
  intro i hi eq path
  have bit : (ofLex (N.score i)).2 = false := by
    rw [← eq] at sel
    exact sel
  apply (free_iff N _).mp (ok _ bit) i hi rfl
  exact transport id (fun j hj => direct j
    ⟨hj.1,(move_strict φ).le_iff_le.mp hj.2.1,hj.2.2⟩) path

theorem change_scores (N : Net I V) {u : I → Score}
    (eq : ∀ i, N.used i → N.score i = u i) :
    (Cut.Safe N ↔ Cut.Safe ⟨N.pair,u,N.used⟩) ∧
    ∀ p : B → V, cuts N p = cuts ⟨N.pair,u,N.used⟩ p := by
  have paint (t d f) : Paint N t d f = Paint ⟨N.pair,u,N.used⟩ t d f := by
    apply propext
    unfold Paint delta
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [eq i hi] <;> rfl
  constructor
  · simp only [Cut.Safe,Free,paint]
  · intro p
    funext t a
    simp only [cuts,Fibre,paint]

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.pull_threshold
#print axioms URMForestLift.Reduction.Cut.lift_reach
#print axioms URMForestLift.Reduction.Cut.move_cuts
#print axioms URMForestLift.Reduction.Cut.move_safe
#print axioms URMForestLift.Reduction.Cut.change_scores
