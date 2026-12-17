import Init
import Orbits

namespace ImageNine
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def plus (k : Kind) (a b : Nat) : Nat :=
  match k with
  | .cyc => (a+b)%9
  | .elm => ((a/3+b/3)%3)*3+(a%3+b%3)%3

def additive (k : Kind) (f : Nat → Nat) : Prop :=
  ∀ a b, a < 9 → b < 9 → f (plus k a b) = plus k (f a) (f b)

-- Decode actual permutation automorphisms with a certificate based solely on
-- the images of the standard generators, not enumeration of function tables.
def basisCode (k : Kind) (f : Nat → Nat) : Nat :=
  match k with
  | .cyc => f 1
  | .elm => (f 3 / 3) * 27 + (f 1 / 3) * 9 + (f 3 % 3) * 3 + f 1 % 3

def elmCode (x y : Nat) : Nat :=
  (y / 3) * 27 + (x / 3) * 9 + (y % 3) * 3 + x % 3

def basisEval (x y : Nat) : Nat → Nat
  | 0 => 0
  | 1 => x
  | 2 => plus .elm x x
  | 3 => y
  | 4 => plus .elm y x
  | 5 => plus .elm y (plus .elm x x)
  | 6 => plus .elm y y
  | 7 => plus .elm (plus .elm y y) x
  | 8 => plus .elm (plus .elm y y) (plus .elm x x)
  | _ => 0

theorem elmCodeCheck :
    ∀ (x y j : Fin 9), basisEval x.val y.val j.val =
      atPoint .elm (elmCode x.val y.val) j.val := by decide

theorem encodeAdditive (k : Kind) (f : Nat → Nat)
    (hf0 : f 0 = 0) (ran : ∀ a, a < 9 → f a < 9)
    (hf : additive k f) :
    basisCode k f < bound k ∧ ∀ a < 9, f a = atPoint k (basisCode k f) a := by
  cases k
  · have h1 := ran 1 (by decide)
    refine ⟨h1,?_⟩
    intro a ha
    induction a with
    | zero => simp [atPoint,hf0]
    | succ a ih =>
      have h2 : a<9 := by omega
      have h3 : plus .cyc a 1 = a+1 := by
        simp only [plus]; exact Nat.mod_eq_of_lt ha
      have h4 := hf a 1 h2 (by decide)
      rw [h3,ih h2] at h4
      simpa [plus,atPoint,basisCode,Nat.mul_succ,Nat.mod_add_mod] using h4
  · have hA := ran 3 (by decide)
    have hB := ran 1 (by decide)
    refine ⟨?_,?_⟩
    · have ha := Nat.mod_lt (f 3) (by decide : 0 < 3)
      have hb := Nat.mod_lt (f 1) (by decide : 0 < 3)
      simp only [basisCode,bound]
      omega
    intro i hi
    change f i = atPoint .elm (elmCode (f 1) (f 3)) i
    rw [← elmCodeCheck ⟨f 1,hB⟩ ⟨f 3,hA⟩ ⟨i,hi⟩]
    change f i = basisEval (f 1) (f 3) i
    -- Span of the two coordinate basis elements.
    have h2 : f 2 = plus .elm (f 1) (f 1) := hf 1 1 (by decide) (by decide)
    have h4 : f 4 = plus .elm (f 3) (f 1) := hf 3 1 (by decide) (by decide)
    have h5 : f 5 = plus .elm (f 3) (f 2) := hf 3 2 (by decide) (by decide)
    have h6 : f 6 = plus .elm (f 3) (f 3) := hf 3 3 (by decide) (by decide)
    have h7 : f 7 = plus .elm (f 6) (f 1) := hf 6 1 (by decide) (by decide)
    have h8 : f 8 = plus .elm (f 6) (f 2) := hf 6 2 (by decide) (by decide)
    have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
       i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases hs with hj|hj|hj|hj|hj|hj|hj|hj|hj <;>
      simp only [hj,basisEval,h8,h7,h6,h5,h4,h2,hf0]

#print axioms encodeAdditive
end ImageNine
