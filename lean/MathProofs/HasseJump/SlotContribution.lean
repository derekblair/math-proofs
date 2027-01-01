import MathProofs.HasseJump.SlotPaintCost
import MathProofs.HasseJump.SlotSupports

/-! # A single recolouring or union product

The three level counts give the sign. Test agreement on each bank
before projecting the joint order down to the output colours.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open Extrema Extrema.Program Sheets SignedBags CountProgram CountProgram.Builder
open HasseTreedepth Param Finset
open scoped Classical
variable {M : CostModel} {A : Type} [Code A] {X Y Z : A → Pins}
  {F G : A → Token → ℕ} {S : A → View Colour} {Q : A → Colour → Colour}
  {C L R W : A → List ℕ} {I J : A → Names} {D : A → ℕ}

theorem check_same (x : PTS M fun a => tokens (X a)) (f : LevelCost M F)
    (g : LevelCost M G) : Check M fun a => Same (X a) (F a) (G a) := by
  have cmp (U : A → Token → ℕ) (h : LevelCost M U) : Check M fun z : (A × Token) × Token =>
      U z.1.1 z.1.2 ≤ U z.1.1 z.2 :=
    Check.leq (h.read PTS.fst.fst' PTS.fst.snd') (h.read PTS.fst.fst' PTS.snd)
  let t := fun a i j => F a i ≤ F a j ↔ G a i ≤ G a j
  exact Check.every x (P := fun a i => ∀ j ∈ X a, t a i j)
    (Check.every (X := fun z : A × Token => X z.1) (P := fun z => t z.1 z.2)
      (pts_up x) ((cmp F f).iffTest (cmp G g)))

private theorem check_painted (x : PTS M fun a => tokens (X a))
    (z : PTS M fun a => tokens (Z a)) (q : PTS M fun u : A × Colour => Q u.1 u.2)
    (s : Readable M S) (c : PTS M C) (d : PTS M D) :
    Check M fun a => (paint (X a) (Z a) (Q a) (S a),D a) = decodeRow (Z a) (C a) := by
  have eq := check_view z (read_paint x z q s) (read_row z c)
    (fun _ => norm_supported _ _ _) (fun _ => norm_supported _ _ _)
  exact (eq.both (Check.natEq d (PTS.getD' c (PTS.const 0) 0))).equiv fun _ =>
    ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

private theorem pts_gate {P : A → Prop} [DecidablePred P] (u : PTS M I) (v : PTS M J)
    (d : PTS M D) (p : Check M P) :
    PTS M fun a => signedPair (I a) (J a) (polarity (D a) * (if P a then 1 else 0)) := by
  refine (p.branch ((u.pair (v.pair d)).comp Targets.pts_productTerm) (PTS.const [])).of_eq
    fun a => ?_
  by_cases h : P a
  · have ne : polarity (D a) ≠ 0 := by simp [polarity]
    simp only [ite_eq_left h,mul_one,signedPair,ite_eq_right ne,Targets.productTerm_eq]
  · simp only [ite_eq_right h,mul_zero,signedPair,ite_true]

theorem pts_recolour (x : PTS M fun a => tokens (X a)) (z : PTS M fun a => tokens (Z a))
    (q : PTS M fun u : A × Colour => Q u.1 u.2) (c : PTS M C) (l : PTS M L) (i : PTS M I) :
    PTS M fun a => signedPair (I a) (1,0) (changeTest (X a) (Z a) (Q a)
      (decodeRow (Z a) (C a)) (decodeRow (X a) (L a)).1 ((L a).getD 0 0)) := by
  have test := check_painted x z q (read_row x l) c (PTS.getD' l (PTS.const 0) 0)
  refine (pts_gate i (PTS.const (1,0)) (PTS.const 0) test).of_eq fun a => ?_
  simp only [changeTest,Extrema.test,polarity,pow_zero,one_mul]

noncomputable def mix (X Y : Pins) (w : List ℕ) :=
  compress (X ∪ Y) (lookup (tokens (X ∪ Y)) w)

noncomputable def contribution (X Y Z : Pins) (b : Bool) (c l r w : List ℕ)
    (i j : Names) : Line :=
  let k := changeTest (X ∪ Y) Z (shift b) (decodeRow Z c)
  signedPair i j (Sheets.charge (mix X Y w) *
    jointTest X Y k (decodeRow X l) (decodeRow Y r) (rank (mix X Y w)))

theorem pts_contribution {B : A → Bool} (x : PTS M fun a => tokens (X a))
    (y : PTS M fun a => tokens (Y a)) (z : PTS M fun a => tokens (Z a))
    (b : PTS M B) (c : PTS M C) (l : PTS M L) (r : PTS M R) (w : PTS M W)
    (i : PTS M I) (j : PTS M J) :
    PTS M fun a => contribution (X a) (Y a) (Z a) (B a) (C a) (L a) (R a) (W a) (I a) (J a) := by
  let U := fun a => decodeRow (X a) (L a)
  let V := fun a => decodeRow (Y a) (R a)
  let T := fun a => mix (X a) (Y a) (W a)
  have u : Readable M fun a => (U a).1 := read_row x l
  have v : Readable M fun a => (V a).1 := read_row y r
  have both := pts_union x y
  have t : LevelCost M fun a => rank (T a) := (field_lookup both w).compressRank both
  have joint : Readable M fun a => fuse (X a) (Y a) (U a).1 (V a).1 (rank (T a)) :=
    read_norm (P := fun a k => (U a).1.2 k ∨ (V a).1.2 k) both t (u.free.either v.free)
  have sh : PTS M fun p : A × Colour => shift (B p.1) p.2 :=
    (pts_up b).pair PTS.snd.snd'
  have degree : PTS M fun a => (U a).2 + (V a).2 :=
    (PTS.getD' l (PTS.const 0) 0).add (PTS.getD' r (PTS.const 0) 0)
  have hit := check_painted (Q := fun a => shift (B a)) both z sh joint c degree
  have agree := (check_same x u.level t).both (check_same y v.level t)
  have levels : PTS M fun a => (T a).numLevels.val := by
    refine (t.classes both).of_eq fun a => ?_
    rw [image_rank,card_range]
  have exponent := levels.add ((u.level.classes x).add (v.level.classes y))
  refine (pts_gate i j exponent (agree.both hit)).of_eq fun a => ?_
  have factor (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)] (d e f : ℕ) :
      polarity d * (if p then polarity e * polarity f * (if q then 1 else 0) else 0) =
        polarity (d + (e + f)) * (if p ∧ q then 1 else 0) := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq,polarity_add,mul_assoc]
  exact congrArg (signedPair (I a) (J a)) (factor
    (Same (X a) (U a).1.1 (rank (T a)) ∧ Same (Y a) (V a).1.1 (rank (T a)))
    ((paint (X a ∪ Y a) (Z a) (shift (B a))
      (fuse (X a) (Y a) (U a).1 (V a).1 (rank (T a))),(U a).2 + (V a).2) =
        decodeRow (Z a) (C a))
    (T a).numLevels.val ((X a).image (U a).1.1).card ((Y a).image (V a).1.1).card)

end HasseJump.Clique.Slots.Syntax.Compiler
