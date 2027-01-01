import MathProofs.HasseJump.ExpressionCoreTime
import MathProofs.HasseJump.ExpressionQuotientClasses

/-! # Exact discovery is equivalent to exact discovery on the unresolved cores

A fast screen returns a tape and a bit. The tape need only be optimal
when the bit is set. Test the component and then its quotient. Only an
uncertified quotient can require a nonconstant call to the solver.
-/

namespace HasseJump.Clique.Search.Cores
open HasseTreedepth Param Slots.Syntax
open LocalSupports (PresentsAt empty)
open Profiles (width quotient)
open Exterior (Tapes Fast fast_input)

abbrev Screen := Poset → Bool × Source

def Sound (d : Bool) (test : Screen) :=
  ∀ p, (test p).1 = true → PresentsAt d p (test p).2 (width d p)

def Reduced (test : Screen) (p : Poset) :=
  Connected p ∧ (quotient p).code.N = p.code.N ∧ (test p).1 = false

def query (test : Screen) (p : Poset) :=
  bif (test p).1 || (test (quotient p)).1 then empty else quotient p

def restore (test : Screen) (w : Poset → Source) (p : Poset) : Source :=
  bif (test p).1 then (test p).2 else Profiles.inflate p
    (bif (test (quotient p)).1 then (test (quotient p)).2 else w (query test p))

variable {d : Bool} {M : CostModel} {test : Screen} {w : Poset → Source}

theorem restore_fits (sound : Sound d test) (p : Poset) {j : ℕ} (lo : width d p ≤ j)
    (ok : (test p).1 = false → (test (quotient p)).1 = false →
      Fits d (quotient p) (w (quotient p)) j) : Fits d p (restore test w p) j := by
  rw [restore]
  cases h : (test p).1 with
  | true => exact ⟨_,lo,sound p h⟩
  | false =>
    rw [Bool.cond_false]
    apply expand
    cases g : (test (quotient p)).1 with
    | true => exact ⟨_,(Profiles.width_eq d p).le.trans lo,sound _ g⟩
    | false =>
      simp only [Bool.cond_false,query,h,g,Bool.false_or]
      exact ok h g

theorem restore_fast (gen : Fast M d (fun _ => True) test)
    (solve : Fast M d (Reduced test) w) :
    Fast M d (OnParts (fun _ => True)) (restore test w) := by
  let A := OnParts (fun _ => True)
  have start := fast_input M d A
  have localTest : Fast M d A test := restrict_fast gen (fun _ _ => trivial)
  have core := start.post Profiles.pts_quotient
  have next : Fast M d A (fun p => test (quotient p)) := by
    exact call core gen (fun p _ => .inr ⟨trivial,(Profiles.width_eq d p).le,Profiles.size_le p⟩)
  have ask : Fast M d A (query test) := by
    have f : PTS M fun z : (Bool × Source) × (Bool × Source) × Poset =>
        bif z.1.1 || z.2.1.1 then empty else z.2.2 :=
      PTS.cond' (PTS.fst.fst'.or' PTS.snd.fst'.fst') (PTS.const empty) PTS.snd.snd'
    exact (localTest.pair (next.pair core)).post f
  have requested : Fast M d A (fun p => w (query test p)) := by
    apply call ask solve
    rintro _ ⟨p,_,i,_,rfl⟩
    rw [query]
    cases h : (test (Parts.part p i)).1 with
    | true => exact .inl rfl
    | false =>
      cases g : (test (quotient (Parts.part p i))).1 with
      | true => exact .inl rfl
      | false =>
        exact .inr ⟨⟨connected p i,Profiles.size_twice _,g⟩,(Profiles.width_eq d _).le,
          Profiles.size_le _⟩
  have f : PTS M fun z : Poset × (Bool × Source) × (Bool × Source) × Source =>
      bif z.2.1.1 then z.2.1.2 else Profiles.inflate z.1
        (bif z.2.2.1.1 then z.2.2.1.2 else z.2.2.2) :=
    PTS.cond' PTS.snd.fst'.fst' PTS.snd.fst'.snd'
      ((PTS.fst.pair (PTS.cond' PTS.snd.snd'.fst'.fst' PTS.snd.snd'.fst'.snd'
        PTS.snd.snd'.snd')).comp Profiles.pts_inflate)
  exact (start.pair (localTest.pair (next.pair requested))).post f

theorem reduction (sound : Sound d test) (gen : Fast M d (fun _ => True) test) :
    Tapes M d (fun _ => True) id ↔ Tapes M d (Reduced test) id := by
  constructor
  · rintro ⟨w,fast,ok⟩
    exact ⟨w,restrict_fast fast (fun _ _ => trivial),fun p _ => ok p trivial⟩
  rintro ⟨w,fast,ok⟩
  apply from_parts (restore_fast gen fast)
  intro p _ i _
  have le := Parts.width_part p i d
  apply restore_fits sound _ le
  intro _ miss
  obtain ⟨k,small,pres⟩ := ok _ ⟨connected p i,Profiles.size_twice _,miss⟩
  exact ⟨k,small.trans ((Profiles.width_eq d _).le.trans le),pres⟩

end HasseJump.Clique.Search.Cores
