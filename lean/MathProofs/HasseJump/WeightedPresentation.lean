import MathProofs.HasseJump.WeightedBounds
import MathProofs.HasseJump.WeightedRecovery

/-! # Weighted queries across presentations of the same order -/

namespace HasseJump.Clique.Verifier.Weighted
open Finset HasseTreedepth Relation

variable {V K L : Type} [DecidableEq V] [Fintype V]
  {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt] {xs : List V}

omit [DecidableEq V] in
theorem cover_reach (x y : V) : lt x y ↔ TransGen (Covers lt) x y := by
  refine ⟨fun h => transGen_covers h,?_⟩
  intro path
  induction path using TransGen.trans_induction_on with
  | single e => exact e.1
  | trans _ _ a b => exact trans_of lt a b

theorem oriented {k : ℕ} {t : Term V (Fin k)}
    (w : V × V → ℕ) (nd : xs.Nodup) (all : ∀ x, x ∈ xs)
    (term : t.Presents false (und (Covers lt))) :
    let u := vertices lt xs w (orient lt t)
    u ∈ exts lt univ ∧ recover xs w (orient lt t) = selOf lt (posUnder u) ∧
      ∀ v ∈ exts lt univ, bumpWeight lt w v ≤ bumpWeight lt w u :=
  vertices_eq w nd all (orient_correct (lt := lt) term).1 (cover_reach (lt := lt))

theorem oriented_trials {k : ℕ} {t : Term V (Fin k)}
    (w : V × V → ℕ) (xs : List V) (term : t.Presents false (und (Covers lt))) :
    trials xs w (orient lt t) ≤ t.nodes * (4*k+1)^2 * work (Fintype.card V) (4*k) := by
  have h := trials_bound xs w (orient lt t)
  rw [palette_card] at h
  exact h.trans (Nat.mul_le_mul_right _ (orient_correct (lt := lt) term).2.2)

variable [DecidableEq K] [Fintype K] [DecidableEq L] [Fintype L]

theorem independent {D E : V → V → Prop} {a : Term V K} {b : Term V L}
    (w : V × V → ℕ) (all : ∀ x, x ∈ xs) (ha : a.Presents true D) (hb : b.Presents true E)
    (da : ∀ x y, lt x y ↔ TransGen D x y) (db : ∀ x y, lt x y ↔ TransGen E x y) :
    recover xs w a = recover xs w b ∧ vertices lt xs w a = vertices lt xs w b := by
  have eq : recover xs w a = recover xs w b := by
    have score := (value_eq (refineWeights w (xs.product xs)) all ha da).trans
      (value_eq (refineWeights w (xs.product xs)) all hb db).symm
    simp only [recover,score]
  exact ⟨eq,by simp only [vertices,eq]⟩

omit [Fintype V] in
theorem refined_bound {w : V × V → ℕ} {d : ℕ} (hw : ∀ e, w e < 2^d)
    {t : Term V K} (valid : t.Valid) {z : Row V K}
    (hz : z ∈ table xs (refineWeights w (xs.product xs)) t) :
    z.2 ≤ t.verts.card * (t.verts.card * 2^(d+xs.length*xs.length)) := by
  obtain ⟨X,f,s,h⟩ := table_sound hz
  refine h.bound valid fun e => ?_
  have len : (xs.product xs).length = xs.length * xs.length := List.length_product _ _
  simpa only [len] using (refineWeights_bits w hw (xs.product xs) e).le

end HasseJump.Clique.Verifier.Weighted
