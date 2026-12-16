import MathProofs.PolyspacePoset.LastProgram

/-! Route by the two filter bits and then the orientation.
A separate lookahead distinguishes the exhausted list from
the nonempty case, whose first length bit is always set. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

def morePick : Family := fun _ r => match r with
  | .pick _ (_::_) _ _ => True
  | _ => False

theorem more_program : Serves morePick := by
  have s := Serves.orAt 3 (single_program true) (single_program false)
    (by rintro n r ⟨d,rfl⟩; rfl) (by rintro n r ⟨d,rfl⟩; rfl)
  have f := Serves.orAt 3 (fork_program true) (fork_program false)
    (by rintro n r ⟨d,rfl⟩; rfl) (by rintro n r ⟨d,rfl⟩; rfl)
  have a := Serves.orAt 2 f s
    (by rintro n r (⟨d,rfl⟩|⟨d,rfl⟩) <;> rfl) (by rintro n r (⟨d,rfl⟩|⟨d,rfl⟩) <;> rfl)
  have b := Serves.orAt 3 last_right_program last_left_program
    (by rintro n r ⟨d,rfl⟩; rfl) (by rintro n r ⟨d,rfl⟩; rfl)
  apply Serves.bitAt 1 b a
  intro n r g
  cases r with
  | pick c xs l a =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      let d : TailData n := (x,xs,l,a)
      cases c with
      | single v q o =>
        cases v
        · exact ⟨false,rfl,Or.inr (Or.inr ⟨(q,o,d),rfl⟩)⟩
        · exact ⟨false,rfl,Or.inr (Or.inl ⟨(q,o,d),rfl⟩)⟩
      | fork v k q o t =>
        cases v
        · exact ⟨false,rfl,Or.inl (Or.inr ⟨(k,q,o,t,d),rfl⟩)⟩
        · exact ⟨false,rfl,Or.inl (Or.inl ⟨(k,q,o,t,d),rfl⟩)⟩
      | last h t =>
        cases h with
        | left j u => exact ⟨true,rfl,Or.inr ⟨(j,u,t,d),rfl⟩⟩
        | right j z i => exact ⟨true,rfl,Or.inl ⟨(j,z,i,t,d),rfl⟩⟩
  | _ => contradiction

def filterHeader (d : Route) :=
  tag d (.seq (bit d false) (.seq (half d) (domain d)))
    (tag d (.seq (inner d) (domain d))
      (.seq (.seq (bit d false) (domain d)) (domain d)))

theorem copies_filter {n : ℕ} (d : Route) (f : Filter (shape n)) :
    Copies d (filterHeader d) (putFilter f) := by
  cases f with
  | single v q o =>
    exact ((((copies_flag d v).cat (copies_domain d q)).cat (copies_domain d o)).off _).off _
  | fork v k q o l =>
    exact ((((((copies_flag d v).cat (copies_nat d k)).cat (copies_domain d q)).cat
      (copies_domain d o)).cat (copies_domain d l)).on _).off _
  | last h l =>
    exact ((copies_flag d false).cat ((copies_half d h).cat (copies_domain d l))).on _

def endPick : Family := fun _ r => match r with
  | .pick _ [] _ _ => True
  | _ => False

def anyPick : Family := fun _ r => match r with
  | .pick .. => True
  | _ => False

theorem pick_program (z : Serves endPick) : Serves anyPick := by
  apply Serves.inspect (.seq tagPair (filterHeader .left)) more_program z
  intro n r g
  cases r with
  | pick c xs l a =>
    have h := (two_bits true true).cat (copies_filter .left c)
    cases xs with
    | nil =>
      refine ⟨_,false,putDomain l ++ putNat a,h,?_,True.intro⟩
      simp [putTask,show putDomain ([] : Domain n) = [false] from rfl]
    | cons x xs =>
      refine ⟨_,true,putNat xs.length ++ (labelFields (x::xs) ++ (putDomain l ++ putNat a)),
        h,?_,True.intro⟩
      simp [putTask,putDomain,put_succ]
  | _ => contradiction

end PolyspacePoset.Store.Physical.Builder
