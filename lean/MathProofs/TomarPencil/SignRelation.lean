import MathProofs.TomarPencil.SignStripe

/-! Subtract the value at parameter zero on each line. This gives
24 equations per state, linear in the 18 site coordinates, the
offsets and the twelve slopes. Certificates take combinations of
these equations over F₃. -/
namespace TomarPencil.Uniform.Sign
open Finset Mixed Cover

abbrev Tags := Cell → Col → Vec
abbrev Data := ℕ → Ix
def values (T : Tags) (v : Data) : Tint := fun p d => (T p d).dot 36 v

def number (a : Cell) := 3*a.1.val+a.2.val
def point (n : ℕ) : Cell := (modI (n/3),modI n)
def coords (X : State) (i : ℕ) :=
  if i%2 = 0 then (X (point (i/2))).1 else (X (point (i/2))).2

def fst (p : Cell) := Vec.atom (2*number p)
def snd (p : Cell) := Vec.atom (2*number p+1)
def pencil (p : Cell) (d : Col) : Vec :=
  if d = 0 then fst p else if d = 1 then snd p else if d = 2 then (snd p).plus (fst p)
  else (snd p).minus (fst p)

@[simp] theorem fst_dot (p X) : (fst p).dot 18 (coords X) = (X p).1 := by
  rw [fst,Vec.dot_atom _ _ _ (by unfold number; omega)]
  have h : ∀ p, point (2*number p / 2) = p ∧ 2*number p % 2 = 0 := by decide
  simp only [coords,(h p).1,ite_eq_left (h p).2]

@[simp] theorem snd_dot (p X) : (snd p).dot 18 (coords X) = (X p).2 := by
  rw [snd,Vec.dot_atom _ _ _ (by unfold number; omega)]
  have h : ∀ p, point ((2*number p+1)/2) = p ∧ (2*number p+1)%2 ≠ 0 := by decide
  simp only [coords,(h p).1,ite_eq_right (h p).2]

theorem pencil_dot (p X d) : (pencil p d).dot 18 (coords X) = form d (X p) := by
  rcases four d with rfl|rfl|rfl|rfl
  · exact fst_dot _ _
  · exact snd_dot _ _
  · change ((snd p).plus (fst p)).dot _ _ = (X p).2 + (X p).1
    simp
  change ((snd p).minus (fst p)).dot _ _ = (X p).2 + 2*(X p).1
  simp only [Vec.dot_minus,fst_dot,snd_dot]
  exact (by decide : ∀ x y : Ix, x-y=x+2*y) _ _

structure Eqn where
  base : Vec
  off : Vec
  rhs : Vec

namespace Eqn
def zero : Eqn := ⟨.zero,.zero,.zero⟩
def plus (a b : Eqn) : Eqn := ⟨a.base.plus b.base,a.off.plus b.off,a.rhs.plus b.rhs⟩
def minus (a b : Eqn) : Eqn := ⟨a.base.minus b.base,a.off.minus b.off,a.rhs.minus b.rhs⟩

def Holds (X : State) (v : Data) (n : ℕ) (a : Eqn) :=
  a.base.dot 18 (coords X) + a.off.dot 36 v = a.rhs.get n

variable {a b : Eqn} {X : State} {v : Data} {n : ℕ}

theorem Holds.plus (p : Holds X v n a) (q : Holds X v n b) : Holds X v n (a.plus b) := by
  unfold Holds at *
  simp only [Eqn.plus,Vec.dot_plus,Vec.get_plus,← p,← q]
  exact add_add_add_comm _ _ _ _

theorem Holds.minus (p : Holds X v n a) (q : Holds X v n b) : Holds X v n (a.minus b) := by
  unfold Holds at *
  simp only [Eqn.minus,Vec.dot_minus,Vec.get_minus,← p,← q]
  exact (by decide : ∀ a b c d : Ix, (a-b)+(c-d)=(a+c)-(b+d)) _ _ _ _
end Eqn

def laws (S : Paint) (T : Tags) (i : ℕ) : Eqn :=
  let d := (lineAt (i/2)).1
  let k := (lineAt (i/2)).2
  let t : Ix := if i%2 = 0 then 1 else 2
  let p := site d k t
  let q := site d k 0
  ⟨((pencil p d).times (coeff (S p d))).minus ((pencil q d).times (coeff (S q d))),
    (T p d).minus (T q d),(signs d k).times t⟩

def combine (f : ℕ → Eqn) (w : Vec) : ℕ → Eqn
  | 0 => Eqn.zero
  | i+1 =>
    let r := combine f w i
    if w.pos.testBit i then r.plus (f i)
    else if w.neg.testBit i then r.minus (f i) else r

def relation (S : Paint) (T : Tags) (w : Vec) := combine (laws S T) w 24

theorem relations {S T X v} (h : Legal S (values T v) X) :
    ∃ n < 4096, ∀ w, Eqn.Holds X v n (relation S T w) := by
  obtain ⟨n,b,g⟩ := slopes h
  have law (i) : Eqn.Holds X v n (laws S T i) := by
    let d := (lineAt (i/2)).1
    let k := (lineAt (i/2)).2
    let t : Ix := if i%2 = 0 then 1 else 2
    have u := g d k t
    simp only [Eqn.Holds,laws,Vec.dot_minus,Vec.dot_times,pencil_dot,Vec.get_times,
      signs_get b]
    unfold read neg values at u
    rw [mul_comm (orientation _ _ _),← u]
    exact (by decide : ∀ a b c d : Ix, (a-b)+(c-d)=(a+c)-(b+d)) _ _ _ _
  refine ⟨n,b,fun w => ?_⟩
  suffices ∀ j, Eqn.Holds X v n (combine (laws S T) w j) from this 24
  intro j
  induction j with
  | zero => simp [combine,Eqn.Holds,Eqn.zero]
  | succ j ih =>
    rw [combine]
    split
    · exact ih.plus (law _)
    split
    · exact ih.minus (law _)
    exact ih

end TomarPencil.Uniform.Sign
