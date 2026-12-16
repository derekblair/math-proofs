import HasseStackCode
import HasseWords

/-! A reusable addition fragment. The two input stacks are
consumed. The reversed result is pushed on the destination.
All other stacks and the old destination suffix are preserved. -/
namespace HasseCounting.Stack

structure Bank (K : Type) where
  x : K
  y : K
  z : K
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

variable {K L : Type} (b : Bank K) (atCarry : Bool → L) (exit : L)

def addCode (c : Bool) : Code K L :=
  .take b.x fun
    | none => .put b.z c (.jump exit)
    | some a => .take b.y fun
      | none => .halt
      | some d => .put b.z (sumBit a d c) (.jump (atCarry (carry a d c)))

variable [DecidableEq K] (s : Store K)

def bank (u v w : List Bool) : Store K := fun j =>
  if j = b.x then u else if j = b.y then v else if j = b.z then w else s j

theorem bank_x (u v w a : List Bool) :
    Function.update (bank b s u v w) b.x a = bank b s a v w := by
  funext j
  by_cases h : j = b.x <;> simp [Function.update,bank,h]

theorem bank_y (u v w a : List Bool) :
    Function.update (bank b s u v w) b.y a = bank b s u a w := by
  funext j
  by_cases h : j = b.y <;> simp [Function.update,bank,h,b.xy.symm]

theorem bank_z (u v w a : List Bool) :
    Function.update (bank b s u v w) b.z a = bank b s u v a := by
  funext j
  by_cases h : j = b.z <;> simp [Function.update,bank,h,b.xz.symm,b.yz.symm]

theorem add_trace (p : Program K L)
    (code : ∀ c, p (atCarry c) = addCode b atCarry exit c)
    (x y z : List Bool) (c : Bool) (h : x.length = y.length) :
    Trace p (some (atCarry c)) (bank b s x y z) (some exit)
      (bank b s [] [] ((addWord x y c).reverse ++ z)) (x.length+1) := by
  have left (u v w) : bank b s u v w b.x = u := by simp [bank]
  have right (u v w) : bank b s u v w b.y = v := by simp [bank,b.xy.symm]
  have dest (u v w) : bank b s u v w b.z = w := by simp [bank,b.xz.symm,b.yz.symm]
  induction x generalizing y z c with
  | nil =>
    have : y = [] := by simpa using h.symm
    subst y
    refine .step ?_ .refl
    simp [code,addCode,execute,left,dest,bank_x,bank_z,addWord]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons d y =>
      rw [addWord,List.reverse_cons,List.append_assoc,List.singleton_append]
      refine .step ?_ (ih y (sumBit a d c :: z) (carry a d c) (by simpa using h))
      simp [code,addCode,execute,left,right,dest,bank_x,bank_y,bank_z]

end HasseCounting.Stack
