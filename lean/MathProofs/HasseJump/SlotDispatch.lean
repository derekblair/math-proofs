import MathProofs.HasseJump.SlotLineScan

/-! # Dispatching a marked instruction on arbitrary child frames -/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open Extrema Extrema.Program CountProgram CountProgram.Builder
open HasseTreedepth Param Finset
noncomputable section

def dispatch (k n : ℕ) (a : Node) (l r : Frame) (c : List ℕ) : Line :=
  let X := leftPins a l
  let Y := rightPins r
  let Z := targetPins a l r
  let i := a.2.2.1
  let j := a.2.2.2
  if a.2.1 < 2 then atom Z a.2.1 (decodeRow Z c) else
  if a.2.1 = 2 then pairScan k n l.1 r.1 X Y Z a.1 c else
  if a.2.1 = 3 then eachRow k n l.1 X fun u e =>
    signedPair e (1,0) (changeTest X Z (rename i j) (decodeRow Z c) u.1 u.2)
  else eachRow k n l.1 X fun u e =>
    signedPair e (1,0) (connect X (a.1,i) (a.1,j) (test (decodeRow X c)) u.1 u.2)

theorem dispatch_eq {k : ℕ} {a : Node} {l r : Frame} (h : support a l r ⊆ range k)
    (n : ℕ) (c : List ℕ) :
    dispatch k n a l r c =
      instructions n a l r (targetPins a l r) (decodeRow (targetPins a l r) c) := by
  obtain ⟨_,left,both⟩ := supports_small h
  by_cases tip : a.2.1 < 2
  · simp only [dispatch,instructions,ite_eq_left tip]
  have x := left (le_of_not_gt tip)
  by_cases forked : a.2.1 = 2
  · obtain ⟨y,xy⟩ := both forked
    simp only [dispatch,instructions,ite_eq_right tip,ite_eq_left forked]
    simpa only [leftPins,rightPins,ite_eq_left forked] using
      pairScan_eq x y xy n l.1 r.1 (targetPins a l r) a.1 c
  by_cases paint : a.2.1 = 3
  · simp only [dispatch,instructions,ite_eq_right tip,ite_eq_right forked,ite_eq_left paint,
      eachRow_eq x,unaryLine] <;> simp only [leftPins,ite_eq_right forked]
  have same : targetPins a l r = leftPins a l := by
    have h0 : a.2.1 ≠ 0 := by omega
    have h1 : a.2.1 ≠ 1 := by omega
    simp only [targetPins,support,outputSet,leftPins,if_neg h0,if_neg h1,if_neg forked,
      if_neg paint]
  simp only [dispatch,instructions,ite_eq_right tip,ite_eq_right forked,ite_eq_right paint,
    same,eachRow_eq x,unaryLine] <;> simp only [leftPins,ite_eq_right forked]

variable {M : CostModel} {A : Type} [Code A] {P : A → Padded} {N : A → ℕ}
  {O : A → Node} {L R : A → Frame} {C : A → List ℕ}

private theorem pts_rename {I J : A → ℕ} (i : PTS M I) (j : PTS M J) :
    PTS M fun z : A × Colour => rename (I z.1) (J z.1) z.2 :=
  PTS.snd.fst'.pair (PTS.ite (c := fun z : A × Colour => z.2.2 = I z.1)
    (PTS.snd.snd'.beq (pts_up i)) (pts_up j) PTS.snd.snd')

theorem pts_dispatch (p : PTS M P) (n : PTS M N) (a : PTS M O)
    (l : PTS M L) (r : PTS M R) (c : PTS M C) :
    PTS M fun u => dispatch (P u).val.1.1 (N u) (O u) (L u) (R u) (C u) := by
  let X := fun u => leftPins (O u) (L u)
  let Z := fun u => targetPins (O u) (L u) (R u)
  have x : PTS M fun u => tokens (X u) := pts_leftPins a l
  have z : PTS M fun u => tokens (Z u) := pts_targetPins a l r
  have d := a.snd'.fst'
  have i := a.snd'.snd'.fst'
  have j := a.snd'.snd'.snd'
  have leaf := pts_atom z d c
  have forked := pts_pairScan p n l.fst' r.fst' x (pts_rightPins r) z a.fst' c
  have paint := pts_eachRow (fun u v e => signedPair e (1,0)
      (changeTest (X u) (Z u) (rename (O u).2.2.1 (O u).2.2.2)
        (decodeRow (Z u) (C u)) v.1 v.2)) p n l.fst' x
    (pts_recolour (X := fun t : A × NamedWord => X t.1) (Z := fun t => Z t.1)
      (Q := fun t => rename (O t.1).2.2.1 (O t.1).2.2.2)
      (pts_up x) (pts_up z) (pts_rename (pts_up i) (pts_up j))
      (pts_up c) PTS.snd.fst' PTS.snd.snd')
  have link := pts_eachRow (fun u v e => signedPair e (1,0)
      (connect (X u) ((O u).1,(O u).2.2.1) ((O u).1,(O u).2.2.2)
        (test (decodeRow (X u) (C u))) v.1 v.2)) p n l.fst' x
    (pts_link (X := fun t : A × NamedWord => X t.1) (pts_up x)
      (pts_up (a.fst'.pair i)) (pts_up (a.fst'.pair j)) (pts_up c) PTS.snd.fst' PTS.snd.snd')
  exact PTS.ite (c := fun u => (O u).2.1 < 2) (d.lt (PTS.const 2)) leaf
    (PTS.ite (c := fun u => (O u).2.1 = 2) (d.beq (PTS.const 2)) forked
      (PTS.ite (c := fun u => (O u).2.1 = 3) (d.beq (PTS.const 3)) paint link))

end
end HasseJump.Clique.Slots.Syntax.Compiler
