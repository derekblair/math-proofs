import MathProofs.HasseJump.AnnotationGuardCost
import MathProofs.HasseJump.AnnotationRewireTime
import MathProofs.HasseJump.AnnotationMixStart

/-! # Empty, leaf and unary instructions on the numerical records
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
open HasseTreedepth Param

variable {M : CostModel}

def initData (i : Option (Ports ℕ)) : Entry ℕ := (startData i,true)

def endBit (s : Entry ℕ) := s.2 && finalTest s.1

abbrev Change := ℕ × ℕ × ℕ

def unary (link : Bool) (z : Change) : Rule (Ports ℕ) (Ports ℕ) :=
  if link then
    ⟨id,fun b x y => !b && (sameColour z.1 x.1 z.2.1 && sameColour z.1 y.1 z.2.2)⟩
  else
    ⟨fun x => (bif sameColour z.1 x.1 z.2.1 then z.2.2 else x.1,x.2),
      fun _ _ _ => false⟩

def changeData (link : Bool) (z : Change) (s : Entry ℕ) : Entry ℕ :=
  let t := (unary link z).applyStore s.1
  (t,s.2 && roomTest z.1 t)

theorem time_unary (link : Bool) : RuleTime M (unary link) := by
  have eq : PTS M fun z : Change × Ports ℕ => sameColour z.1.1 z.2.1 z.1.2.1 :=
    time_colour.use PTS.fst.fst' PTS.snd.fst' PTS.fst.snd'.fst'
  cases link
  · exact ⟨(PTS.cond' eq PTS.fst.snd'.snd' PTS.snd.fst').pair PTS.snd.snd',
      fun _ => PTS.const false⟩
  · refine ⟨PTS.snd,fun b => ?_⟩
    have fst : PTS M fun z : Change × Ports ℕ × Ports ℕ => z.1 := PTS.fst
    exact (PTS.const (!b)).and'
      ((time_colour.use fst.fst' PTS.snd.fst'.fst' fst.snd'.fst').and'
        (time_colour.use fst.fst' PTS.snd.snd'.fst' fst.snd'.snd'))

theorem pts_changeData (link : Bool) :
    PTS M fun z : Change × Entry ℕ => changeData link z.1 z.2 := by
  have run : PTS M fun z : Change × Entry ℕ => (unary link z.1).applyStore z.2.1 :=
    (PTS.fst.pair PTS.snd.fst').comp (time_unary link).store
  exact run.pair (PTS.snd.snd'.and' ((PTS.fst.fst'.pair run).comp pts_roomTest))

variable (k : ℕ) [NeZero k]

theorem initData_eq (i : Option (Ports ℕ)) :
    entryRead (colour k) (initData i) =
      (engine.start (i.map (portMap (colour k))),true) :=
  Prod.ext (startData_eq _ _) rfl

theorem endBit_eq (s : Entry ℕ) :
    endBit s = pass (entryRead (colour k) s) :=
  congrArg (fun b => s.2 && b) (finalTest_eq (colour k) s.1)

def operation {I : Type} (f : I → I) (p : Panel I) : Rule (Ports I) (Ports I) :=
  ⟨Script.rename f,fun b i j => !b && p i.1 j.1⟩

theorem changeData_eq {link : Bool} {i j : ℕ} {f : Fin k → Fin k} {p : Panel (Fin k)}
    (h : Matches (portMap (colour k)) (portMap (colour k))
      (unary link (k,i,j)) (operation f p)) (s : Entry ℕ) :
    entryRead (colour k) (changeData link (k,i,j) s) =
      step f p (entryRead (colour k) s) := by
  dsimp only [entryRead,changeData,step]
  rw [roomTest_eq,h.store] <;> rfl

theorem paint_eq (i j : Fin k) (s : Entry ℕ) :
    entryRead (colour k) (changeData false (k,i.val,j.val) s) =
      step (Term.recode i j) (fun _ _ => false) (entryRead (colour k) s) := by
  apply changeData_eq
  constructor
  · intro x
    have eq := (tests_colour (k := k)) x.1 i.val
    rw [colour_val] at eq
    change (colour k (bif sameColour k x.1 i.val then j.val else x.1),x.2) =
      (Term.recode i j (colour k x.1),x.2)
    by_cases h : colour k x.1 = i
    · rw [eq.mpr h,Bool.cond_true,colour_val,Term.recode,if_pos h]
    · rw [Bool.eq_false_iff.mpr (mt eq.mp h),Bool.cond_false,Term.recode,if_neg h]
  · intro b x y
    cases b <;> rfl

theorem link_eq (i j : Fin k) (s : Entry ℕ) :
    entryRead (colour k) (changeData true (k,i.val,j.val) s) =
      step id (fun u v => decide (u = i ∧ v = j)) (entryRead (colour k) s) := by
  apply changeData_eq
  refine ⟨fun _ => rfl,?_⟩
  intro b x y
  change (!b && (sameColour k x.1 i.val && sameColour k y.1 j.val)) =
    (!b && decide (colour k x.1 = i ∧ colour k y.1 = j))
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,tests_colour (k := k) x.1 i.val,
    tests_colour (k := k) y.1 j.val,colour_val,colour_val,decide_eq_true_eq]

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
