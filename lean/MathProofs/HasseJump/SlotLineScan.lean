import MathProofs.HasseJump.SlotContribution
import MathProofs.HasseJump.SlotJointWords
import MathProofs.HasseJump.SlotLinkCost
import MathProofs.HasseJump.SlotPairedWrites
import MathProofs.HasseJump.SlotDigitCost

/-! # Numerical loops for one output line

Cap all dimensions before generating vectors. This makes even the
unused arguments of a leaf safe to evaluate on an arbitrary request.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open Extrema Extrema.Program CountProgram CountProgram.Builder
open HasseTreedepth Param
noncomputable section

abbrev NamedWord := Postorder.Named (List ℕ)

def eachRow (k n m : ℕ) (X : Pins) (f : Row → Names → Line) : Line :=
  (labelled m (rows n (capped k X.card))).flatMap fun p => f (decodeRow X p.1) p.2

theorem eachRow_eq {X : Pins} {k : ℕ} (small : X.card ≤ 4*k) (n m : ℕ)
    (f : Row → Names → Line) :
    eachRow k n m X f = (order X n).flatMap fun u => f u (locate m (order X n) u) := by
  rw [eachRow,capped,min_eq_left small,← order_codes,labelled_eq,List.flatMap_map]
  apply List.flatMap_congr
  intro u hu
  simp only [Function.comp_def,decode_code hu]

def cross (k : ℕ) (X Y Z : Pins) (b : Bool) (c : List ℕ) (u v : Row) (i j : Names) :=
  (catalogue 1 (capped k (X ∪ Y).card)).flatMap fun w =>
    signedPair i j (Sheets.charge (mix X Y w) *
      jointTest X Y (changeTest (X ∪ Y) Z (shift b) (decodeRow Z c))
        u v (SignedBags.rank (mix X Y w)))

def pairScan (k n m s : ℕ) (X Y Z : Pins) (b : Bool) (c : List ℕ) :=
  sortedLine (eachRow k n m X fun u i =>
    eachRow k n s Y fun v j => cross k X Y Z b c u v i j)

theorem pairScan_eq {k : ℕ} {X Y : Pins} (hx : X.card ≤ 4*k) (hy : Y.card ≤ 4*k)
    (both : (X ∪ Y).card ≤ 4*k) (n m s : ℕ) (Z : Pins) (b : Bool) (c : List ℕ) :
    pairScan k n m s X Y Z b c =
      sortedLine (jointLine X Y (order X n) (order Y n)
        (locate m (order X n)) (locate s (order Y n))
        (changeTest (X ∪ Y) Z (shift b) (decodeRow Z c))) := by
  rw [← fromWords_eq]
  simp only [pairScan,eachRow_eq hx,eachRow_eq hy,fromWords,jointWords,List.flatMap_map,
    Function.comp_def,cross,capped,min_eq_left both,mix]

variable {M : CostModel} {A : Type} [Code A] {P : A → Padded} {N U V : A → ℕ}
  {X Y Z : A → Pins} {B : A → Bool} {C : A → List ℕ}

theorem pts_card (x : PTS M fun a => tokens (X a)) :
    PTS M fun a => (X a).card :=
  (PTS.length' x).of_eq fun _ => (token_length _).symm

theorem pts_eachRow (f : A → Row → Names → Line) (p : PTS M P) (n : PTS M N)
    (m : PTS M U) (x : PTS M fun a => tokens (X a))
    (body : PTS M fun z : A × NamedWord => f z.1 (decodeRow (X z.1) z.2.1) z.2.2) :
    PTS M fun a => eachRow (P a).val.1.1 (N a) (U a) (X a) (f a) :=
  PTS.flatMap₂ (F := fun a (e : NamedWord) => f a (decodeRow (X a) e.1) e.2)
    (pts_labelled m (pts_rows p n (pts_card x))) body

theorem pts_cross {L R : A → List ℕ} {I J : A → Names}
    (p : PTS M P) (x : PTS M fun a => tokens (X a)) (y : PTS M fun a => tokens (Y a))
    (z : PTS M fun a => tokens (Z a)) (b : PTS M B) (c : PTS M C)
    (l : PTS M L) (r : PTS M R) (i : PTS M I) (j : PTS M J) :
    PTS M fun a => cross (P a).val.1.1 (X a) (Y a) (Z a) (B a) (C a)
      (decodeRow (X a) (L a)) (decodeRow (Y a) (R a)) (I a) (J a) := by
  have t := pts_orders p (pts_card (pts_union x y))
  exact PTS.flatMap₂ (F := fun a w =>
    contribution (X a) (Y a) (Z a) (B a) (C a) (L a) (R a) w (I a) (J a)) t
    (pts_contribution (X := fun e : A × List ℕ => X e.1) (Y := fun e => Y e.1) (Z := fun e => Z e.1)
      (pts_up x) (pts_up y) (pts_up z) (pts_up b) (pts_up c) (pts_up l) (pts_up r)
      PTS.snd (pts_up i) (pts_up j))

theorem pts_pairScan (p : PTS M P) (n : PTS M N) (m : PTS M U) (s : PTS M V)
    (x : PTS M fun a => tokens (X a)) (y : PTS M fun a => tokens (Y a))
    (z : PTS M fun a => tokens (Z a)) (b : PTS M B) (c : PTS M C) :
    PTS M fun a => pairScan (P a).val.1.1 (N a) (U a) (V a) (X a) (Y a) (Z a)
      (B a) (C a) := by
  let body := fun a u i v j =>
    cross (P a).val.1.1 (X a) (Y a) (Z a) (B a) (C a) u v i j
  have inner : PTS M fun e : A × NamedWord =>
      eachRow (P e.1).val.1.1 (N e.1) (V e.1) (Y e.1)
        (body e.1 (decodeRow (X e.1) e.2.1) e.2.2) := by
    refine pts_eachRow (X := fun e : A × NamedWord => Y e.1)
      (fun e => body e.1 (decodeRow (X e.1) e.2.1) e.2.2)
      (pts_up p) (pts_up n) (pts_up s) (pts_up y) ?_
    exact pts_cross (X := fun e : (A × NamedWord) × NamedWord => X e.1.1)
      (Y := fun e => Y e.1.1) (Z := fun e => Z e.1.1)
      (pts_up (pts_up p)) (pts_up (pts_up x)) (pts_up (pts_up y)) (pts_up (pts_up z))
      (pts_up (pts_up b)) (pts_up (pts_up c)) PTS.fst.snd'.fst' PTS.snd.fst'
      PTS.fst.snd'.snd' PTS.snd.snd'
  exact (pts_eachRow (fun a u i =>
    eachRow (P a).val.1.1 (N a) (V a) (Y a) (body a u i)) p n m x inner).comp pts_sortedLine

end
end HasseJump.Clique.Slots.Syntax.Compiler
