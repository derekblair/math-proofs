import MathProofs.TomarPencil.SignRelation

/-! A row combination without site coefficients has a single value
throughout a full family. Two combinations reading independent forms at
one site must take every ordered pair of values. -/
namespace TomarPencil.Uniform.Sign
open Finset Mixed Cover

def mask (v : Vec) (t : Ix) :=
  if t = 0 then cut (low 4096) (v.pos ||| v.neg)
  else if t = 1 then v.pos else cut v.neg v.pos

theorem in_mask {n : ℕ} (h : n < 4096) (v : Vec) (t : Ix) :
    (mask v t).testBit n = true ↔ v.get n = t := by
  rcases three t with rfl|rfl|rfl <;>
    simp (config := { decide := true }) [mask,Vec.get,cut_bit,low_bit,h,Nat.testBit_or] <;>
    cases v.pos.testBit n <;> cases v.neg.testBit n <;> decide

structure Probe where
  a : Vec
  b : Vec
  p : Cell
  d : Col
  e : Col
  i : Ix
  j : Ix

def hit (f : Vec → Eqn) (q : Probe) : ℕ :=
  let a := f q.a
  let b := f q.b
  if a.base = pencil q.p q.d ∧ b.base = pencil q.p q.e ∧ (q.d ≠ q.e ∨ q.a = q.b ∧ q.i = q.j)
  then mask a.rhs q.i &&& mask b.rhs q.j
  else low 4096

def Rows (f : Vec → Eqn) (v : Data) (n : ℕ) :=
  ∃ X, ∀ w, Eqn.Holds X v n (f w)

def Available (f : Vec → Eqn) (v : Data) (m : ℕ) :=
  ∀ q, ∃ n < 4096, Rows f v n ∧ m.testBit n = true ∧ (hit f q).testBit n = true

theorem start {S T v} (h : Full S (values T v)) :
    Available (relation S T) v (low 4096) := by
  let f := relation S T
  intro q
  let a := f q.a
  let b := f q.b
  by_cases ok : a.base = pencil q.p q.d ∧ b.base = pencil q.p q.e ∧ (q.d ≠ q.e ∨ q.a = q.b ∧ q.i = q.j)
  · have u : ∃ x : Cell, form q.d x + a.off.dot 36 v = q.i ∧ form q.e x + b.off.dot 36 v = q.j := by
      by_cases diff : q.d = q.e
      · obtain ⟨i,j⟩ := And.intro diff (ok.2.2.resolve_left (not_not.mpr diff))
        -- The two right sides can have different constant terms. In the
        -- equal-direction case the certificate uses the very same combination.
        have eq : a.off = b.off := by
          exact congrArg (fun w => (f w).off) ((ok.2.2.resolve_left (not_not.mpr i)).1)
        rw [eq,i,j.2]
        exact (by decide : ∀ d i j, ∃ x, form d x + i = j ∧ form d x + i = j) _ _ _
      have g : ∀ d e i j, d ≠ e → ∃ x, form d x = i ∧ form e x = j := by decide
      obtain ⟨x,r,s⟩ := g q.d q.e (q.i - a.off.dot 36 v) (q.j - b.off.dot 36 v) diff
      exact ⟨x,by rw [r,sub_add_cancel],by rw [s,sub_add_cancel]⟩
    obtain ⟨x,i,j⟩ := u
    obtain ⟨X,t,r⟩ := h q.p x
    obtain ⟨n,c,z⟩ := relations t
    refine ⟨n,c,⟨X,z⟩,low_bit.mpr c,?_⟩
    rw [hit,ite_eq_left ok,Nat.testBit_and,Bool.and_eq_true,in_mask c,in_mask c]
    have ra : a.base.dot 18 (coords X) + a.off.dot 36 v = a.rhs.get n := z q.a
    have rb : b.base.dot 18 (coords X) + b.off.dot 36 v = b.rhs.get n := z q.b
    rw [ok.1,pencil_dot,r] at ra
    rw [ok.2.1,pencil_dot,r] at rb
    exact ⟨ra.symm.trans i,rb.symm.trans j⟩
  obtain ⟨X,t,_⟩ := h q.p q.p
  obtain ⟨n,c,z⟩ := relations t
  exact ⟨n,c,⟨X,z⟩,low_bit.mpr c,by rw [hit,ite_eq_right ok]; exact low_bit.mpr c⟩

theorem restrict {f v m} (h : Available f v m) (s : ℕ)
    (all : ∀ n < 4096, Rows f v n → s.testBit n = true) : Available f v (m &&& s) := by
  intro q
  obtain ⟨n,c,g,t,u⟩ := h q
  exact ⟨n,c,g,by rw [Nat.testBit_and,t,all n c g]; rfl,u⟩

theorem fixed {n f v} (b : n < 4096) (r : Rows f v n) {w : Vec} (z : (f w).base = Vec.zero) :
    (mask (f w).rhs ((f w).off.dot 36 v)).testBit n = true := by
  obtain ⟨X,h⟩ := r
  have a := h w
  rw [Eqn.Holds,z,Vec.dot_zero,zero_add] at a
  exact (in_mask b _ _).mpr a.symm

end TomarPencil.Uniform.Sign
