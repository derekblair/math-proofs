import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Subgroup.Ker

/-! Semantic forward and inverse rules for two-row affine slit profiles. -/
namespace SignedSlitRows

structure Row (M : Type*) where
  first : Int
  second : Int
  carry : M

variable {M : Type*} [AddCommGroup M]

def eval (x a b : M) (r : Row M) : M :=
  x + r.first • a + r.second • b + r.carry

def displacement (T : M ≃+ M) (z : M) : M := T z-z

def fwd (T : M ≃+ M) (x a b : M) (side : Bool) (r : Row M) : Row M :=
  ⟨r.first + (if side then 0 else 1), r.second + (if side then 1 else 0),
    displacement T x + r.first • displacement T a + r.second • displacement T b + T r.carry⟩

def rev (T : M ≃+ M) (x a b : M) (side : Bool) (r : Row M) : Row M :=
  let u := r.first - (if side then 0 else 1)
  let v := r.second - (if side then 1 else 0)
  ⟨u,v,T.symm (r.carry - displacement T x - u • displacement T a - v • displacement T b)⟩

theorem eval_fwd (T : M ≃+ M) (x a b : M) (side : Bool) (r : Row M) :
    eval x a b (fwd T x a b side r) = T (eval x a b r) + (if side then b else a) := by
  cases side <;>
    simp [eval, fwd, displacement, map_add, map_zsmul, add_zsmul, zsmul_sub] <;> abel

theorem eval_rev (T : M ≃+ M) (x a b : M) (side : Bool) (r : Row M) :
    eval x a b (rev T x a b side r) = T.symm (eval x a b r - (if side then b else a)) := by
  apply T.injective
  cases side <;>
    simp [eval, rev, displacement, map_add, map_zsmul, sub_zsmul, zsmul_sub] <;> abel

abbrev Cell (X : Type*) := Bool × Bool × X

def symbolicStep (T : M ≃+ M) (x a b : M) (c : Cell (Row M)) (label : Nat) :
    Cell (Row M) :=
  match label with
  | 1 => (!c.1,c.2.1,if c.1 then rev T x a b c.2.1 c.2.2 else fwd T x a b c.2.1 c.2.2)
  | 2 => (!c.1,!c.2.1,c.2.2)
  | _ => (!c.1,c.2.1,c.2.2)

def actualStep (T : M ≃+ M) (a b : M) (c : Cell M) (label : Nat) : Cell M :=
  match label with
  | 1 =>
    let d := if c.2.1 then b else a
    (!c.1,c.2.1,if c.1 then T.symm (c.2.2-d) else T c.2.2+d)
  | 2 => (!c.1,!c.2.1,c.2.2)
  | _ => (!c.1,c.2.1,c.2.2)

def realize (x a b : M) (c : Cell (Row M)) : Cell M :=
  (c.1,c.2.1,eval x a b c.2.2)

theorem step_realization (T : M ≃+ M) (x a b : M) (c : Cell (Row M)) (label : Nat) :
    realize x a b (symbolicStep T x a b c label) =
      actualStep T a b (realize x a b c) label := by
  match label with
  | 0 => rfl
  | 1 =>
    rcases c with ⟨s,r,p⟩
    cases s <;> simp [symbolicStep, actualStep, realize, eval_fwd, eval_rev]
  | 2 => rfl
  | n+3 => rfl

theorem tape_realization (T : M ≃+ M) (x a b : M) (word : List Nat) (c : Cell (Row M)) :
    realize x a b (word.foldl (symbolicStep T x a b) c) =
      word.foldl (actualStep T a b) (realize x a b c) := by
  induction word generalizing c with
  | nil => rfl
  | cons e word ih => rw [List.foldl_cons, List.foldl_cons, ih, step_realization]

def displacementHom (T : M ≃+ M) : M →+ M where
  toFun := displacement T
  map_zero' := by simp [displacement]
  map_add' x y := by simp [displacement, map_add] <;> abel

abbrev image (T : M ≃+ M) : AddSubgroup M := (displacementHom T).range

theorem displacement_mem (T : M ≃+ M) (x : M) : displacement T x ∈ image T :=
  ⟨x,rfl⟩

theorem map_image (T : M ≃+ M) {p : M} (h : p ∈ image T) : T p ∈ image T := by
  rcases h with ⟨x,rfl⟩
  refine ⟨T x,?_⟩
  change displacement T (T x) = T (displacement T x)
  rw [displacement, displacement, map_sub]

theorem inv_image (T : M ≃+ M) {p : M} (h : p ∈ image T) : T.symm p ∈ image T := by
  rcases h with ⟨x,rfl⟩
  refine ⟨T.symm x,?_⟩
  change displacement T (T.symm x) = T.symm (displacement T x)
  simp [displacement, map_sub]

theorem carry_fwd (T : M ≃+ M) (x a b : M) (side : Bool) (r : Row M)
    (h : r.carry ∈ image T) : (fwd T x a b side r).carry ∈ image T := by
  let J := image T
  change displacement T x + r.first • displacement T a +
    r.second • displacement T b + T r.carry ∈ J
  exact J.add_mem
    (J.add_mem
      (J.add_mem (displacement_mem T x) (J.zsmul_mem (displacement_mem T a) _))
      (J.zsmul_mem (displacement_mem T b) _))
    (map_image T h)

theorem carry_rev (T : M ≃+ M) (x a b : M) (side : Bool) (r : Row M)
    (h : r.carry ∈ image T) : (rev T x a b side r).carry ∈ image T := by
  let J := image T
  unfold rev
  apply inv_image T
  exact J.sub_mem
    (J.sub_mem
      (J.sub_mem h (displacement_mem T x))
      (J.zsmul_mem (displacement_mem T a) _))
    (J.zsmul_mem (displacement_mem T b) _)

theorem carry_step (T : M ≃+ M) (x a b : M) (c : Cell (Row M)) (label : Nat)
    (h : c.2.2.carry ∈ image T) :
    (symbolicStep T x a b c label).2.2.carry ∈ image T := by
  match label with
  | 0 => exact h
  | 1 =>
    rcases c with ⟨s,r,p⟩
    cases s with
    | false => exact carry_fwd T x a b r p h
    | true => exact carry_rev T x a b r p h
  | 2 => exact h
  | n+3 => exact h

theorem carry_tape (T : M ≃+ M) (x a b : M) (word : List Nat) (c : Cell (Row M))
    (h : c.2.2.carry ∈ image T) :
    ((word.foldl (symbolicStep T x a b) c).2.2).carry ∈ image T := by
  induction word generalizing c with
  | nil => exact h
  | cons e word ih =>
    rw [List.foldl_cons]
    exact ih _ (carry_step T x a b c e h)

def relationEval (a b : M) (r : Row M) : M :=
  r.first • a + r.second • b + r.carry

def relationImage (T : M ≃+ M) (a b : M) (r : Row M) : M :=
  r.first • displacement T a + r.second • displacement T b + displacement T r.carry

theorem relationImage_eq (T : M ≃+ M) (a b : M) (r : Row M) :
    relationImage T a b r = displacement T (relationEval a b r) := by
  change relationImage T a b r = displacementHom T (relationEval a b r)
  simp only [relationImage, relationEval, map_add, map_zsmul]
  exact rfl

/-- Sound terminal when a hypothetical zero row has nonzero displacement. -/
theorem nonzero_image_terminal (T : M ≃+ M) (a b : M) (r : Row M)
    (hn : relationImage T a b r ≠ 0) : relationEval a b r ≠ 0 := by
  intro hv
  rw [relationImage_eq, hv, displacement, map_zero, sub_zero] at hn
  exact hn rfl

/-- A purely image-coordinate row can vanish only at zero carry. -/
theorem nonzero_carry_terminal (a b c : M) (hc : c ≠ 0) :
    relationEval a b ⟨0,0,c⟩ ≠ 0 := by simpa [relationEval] using hc

theorem signed_offset_fixed (T : M ≃+ M) (a z : M)
    (hz : z ∈ image T) (he : a + z = 0) : ∃ y, T y + a = y := by
  rcases hz with ⟨y,hy⟩
  change T y - y = z at hy
  have hh : T y = z+y := sub_eq_iff_eq_add.mp hy
  refine ⟨y,?_⟩
  calc
    T y + a = (z+y)+a := congrArg (fun t => t+a) hh
    _ = y+(a+z) := by abel
    _ = y := by rw [he, add_zero]

/-- The first unit axis relation is incompatible with proper local matching. -/
theorem first_axis_terminal (T : M ≃+ M) (a b z : M)
    (hz : z ∈ image T) (proper : ∀ y, T y + a ≠ y) :
    relationEval a b ⟨1,0,z⟩ ≠ 0 := by
  intro h
  have he : a+z=0 := by simpa [relationEval] using h
  rcases signed_offset_fixed T a z hz he with ⟨y,hy⟩
  exact proper y hy

theorem second_axis_terminal (T : M ≃+ M) (a b z : M)
    (hz : z ∈ image T) (proper : ∀ y, T y + b ≠ y) :
    relationEval a b ⟨0,1,z⟩ ≠ 0 := by
  intro h
  have he : b+z=0 := by simpa [relationEval] using h
  rcases signed_offset_fixed T b z hz he with ⟨y,hy⟩
  exact proper y hy

section CoordinateTransfer

variable {J : Type*} [AddCommGroup J]

def embedRow (inc : J →+ M) (r : Row J) : Row M :=
  ⟨r.first,r.second,inc r.carry⟩

structure Restricted (T : M ≃+ M) (x a b : M) (J : Type*) [AddCommGroup J] where
  inc : J →+ M
  e : J ≃+ J
  intertwine : ∀ z, T (inc z) = inc (e z)
  start : J
  left : J
  right : J
  start_spec : inc start = displacement T x
  left_spec : inc left = displacement T a
  right_spec : inc right = displacement T b

variable {T : M ≃+ M} {x a b : M}

theorem Restricted.inv_intertwine (R : Restricted T x a b J) (z : J) :
    T.symm (R.inc z) = R.inc (R.e.symm z) := by
  apply T.injective
  rw [T.apply_symm_apply,R.intertwine,R.e.apply_symm_apply]

def Restricted.smallFwd (R : Restricted T x a b J) (side : Bool) (r : Row J) : Row J :=
  ⟨r.first + (if side then 0 else 1), r.second + (if side then 1 else 0),
    R.start + r.first • R.left + r.second • R.right + R.e r.carry⟩

def Restricted.smallRev (R : Restricted T x a b J) (side : Bool) (r : Row J) : Row J :=
  let u := r.first - (if side then 0 else 1)
  let v := r.second - (if side then 1 else 0)
  ⟨u,v,R.e.symm (r.carry - R.start - u • R.left - v • R.right)⟩

theorem Restricted.fwd_intertwine (R : Restricted T x a b J) (side : Bool) (r : Row J) :
    embedRow R.inc (R.smallFwd side r) = fwd T x a b side (embedRow R.inc r) := by
  simp only [embedRow, Restricted.smallFwd, fwd, map_add, map_zsmul, R.start_spec,
    R.left_spec, R.right_spec, R.intertwine]

theorem Restricted.rev_intertwine (R : Restricted T x a b J) (side : Bool) (r : Row J) :
    embedRow R.inc (R.smallRev side r) = rev T x a b side (embedRow R.inc r) := by
  simp only [embedRow, Restricted.smallRev, rev, map_sub, map_zsmul, ← R.start_spec,
    ← R.left_spec, ← R.right_spec, R.inv_intertwine]

def Restricted.smallStep (R : Restricted T x a b J) (c : Cell (Row J)) (label : Nat) :
    Cell (Row J) :=
  match label with
  | 1 => (!c.1,c.2.1,if c.1 then R.smallRev c.2.1 c.2.2 else R.smallFwd c.2.1 c.2.2)
  | 2 => (!c.1,!c.2.1,c.2.2)
  | _ => (!c.1,c.2.1,c.2.2)

def Restricted.embedCell (R : Restricted T x a b J) (c : Cell (Row J)) : Cell (Row M) :=
  (c.1,c.2.1,embedRow R.inc c.2.2)

theorem Restricted.step_intertwine (R : Restricted T x a b J)
    (c : Cell (Row J)) (label : Nat) :
    R.embedCell (R.smallStep c label) = symbolicStep T x a b (R.embedCell c) label := by
  match label with
  | 0 => rfl
  | 1 =>
    rcases c with ⟨s,r,p⟩
    cases s <;> simp [Restricted.embedCell, Restricted.smallStep, symbolicStep,
      R.fwd_intertwine, R.rev_intertwine]
  | 2 => rfl
  | n+3 => rfl

theorem Restricted.restricted_tape (R : Restricted T x a b J)
    (c : Cell (Row J)) (word : List Nat) :
    realize x a b (R.embedCell (word.foldl R.smallStep c)) =
      word.foldl (actualStep T a b) (realize x a b (R.embedCell c)) := by
  induction word generalizing c with
  | nil => rfl
  | cons e w ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,R.step_intertwine,step_realization]

#print axioms Restricted.restricted_tape
end CoordinateTransfer

#print axioms nonzero_image_terminal
#print axioms nonzero_carry_terminal
#print axioms first_axis_terminal
#print axioms second_axis_terminal

#print axioms carry_tape

#print axioms eval_fwd
#print axioms eval_rev
#print axioms tape_realization

end SignedSlitRows
