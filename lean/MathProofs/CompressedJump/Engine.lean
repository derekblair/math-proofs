import MathProofs.CompressedJump.TopOrder

/-! # Direct scheduler on one cached active antichain -/
namespace CompressedJump.Scheduler.Fast
open Batch Bulk
variable {α : Type*} [DecidableEq α]

/-- One indexed counter update per written base letter. Multiple
occurrences (including a repeated leader) use the updated counter. -/
def debitBase (k : Nat) (r : α → Int) : List α → α → Int
  | [] => r
  | a :: u =>
    let v := r a - k
    debitBase k (fun x => if x = a then v else r x) u

theorem debitBase_eq (k : Nat) (r : α → Int) (u : List α) :
    debitBase k r u = shift r u k := by
  induction u generalizing r with
  | nil => funext; simp [debitBase,shift]
  | cons a u ih =>
    rw [debitBase,ih]
    funext x
    simp only [shift,List.count_cons,beq_iff_eq]
    by_cases e : x = a
    · subst x;simp [Int.mul_add];omega
    · simp [e,Ne.symm e]

inductive Mode where
  | fast
  | near
  | tail
  deriving DecidableEq, Repr

structure Move (α : Type*) where
  base : List α
  times : Nat
  mode : Mode

def Move.single (y : α) (mode : Mode) : Move α := ⟨[y],1,mode⟩

def Move.exit (m : Move α) (x : α) := (last (some x) m.base).getD x
def Move.pay (m : Move α) (r : α → Int) := debitBase m.times r m.base

variable (s : Data α) (A : List α) (r : α → Int) (x y : α) (mode : Mode)

def tieMove (T : List α) (k : Nat) : Move α :=
  if k = 0 then .single y .tail
  else
    let u := arrange (some x) T
    let v := arrange (stop true u) T
    ⟨u,if v = u then k else 1,.fast⟩

def leadMove (d : α) : Move α :=
  if mode = .near ∨ x = d then .single y mode
  else
    let B := A.erase d
    let H := high s B r
    let T := group s B r H
    let k := pairedRounds s.N B r (value s r) H d T.length
    if k = 0 then .single y .near else ⟨weave d T,k,.fast⟩

def step : Move α :=
  if mode = .tail then .single y .tail
  else
    let H := high s A r
    let T := group s A r H
    match T with
    | [d] => leadMove s A r x y mode d
    | _ => tieMove x y T (rounds s.N A r (value s r) H)

/-- Stop on the literal that exhausts a type. Near mode inhibits
leader batching until the first tie. Tail mode only emits literals. -/
def loop : Nat → (α → Int) → α → Mode → Code α
  | 0, _, _, _ => []
  | fuel+1, stock, prev, state =>
    let a := (next s A stock prev).getD prev
    if stock a = 1 then [([a],1)]
    else
      let m := step s A stock prev a state
      (m.base,m.times) :: loop fuel (m.pay stock) (m.exit prev) m.mode

def ticks (q : Nat) := 8*q + 8

theorem loop_length (fuel : Nat) :
    (loop s A fuel r x mode).length ≤ fuel := by
  induction fuel generalizing r x mode with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [loop]
    split
    · simp
    · exact Nat.succ_le_succ (ih ..)

omit [DecidableEq α] in
theorem group_size (H : Int) : (group s A r H).length ≤ A.length :=
  (List.mergeSort_perm ..).length_eq.le.trans (List.length_filter_le ..)

theorem step_width (m : 0 < A.length) :
    (step s A r x y mode).base.length ≤ 2*A.length := by
  have lit (b) : (Move.single y b).base.length ≤ 2*A.length := by
    change 1 ≤ _;omega
  simp only [step]
  split
  · exact lit _
  split
  · next d _ =>
    simp only [leadMove]
    split
    · exact lit _
    split
    · exact lit _
    · simp only [weave_length]
      exact Nat.mul_le_mul_left _ ((group_size ..).trans (List.length_erase_le ..))
  · simp only [tieMove]
    split
    · exact lit _
    · simp only [(arrange_perm _ _).length_eq]
      exact (group_size ..).trans (by omega)

theorem loop_width (m : 0 < A.length) (fuel : Nat) :
    Narrow (2*A.length) (loop s A fuel r x mode) := by
  induction fuel generalizing r x mode with
  | zero => simp [loop,Narrow]
  | succ n ih =>
    simp only [loop]
    split
    · exact prepend (by simp;omega) (by simp [Narrow])
    · exact narrow_cons.mpr ⟨step_width _ _ _ _ _ _ m,ih _ _ _⟩

end CompressedJump.Scheduler.Fast
