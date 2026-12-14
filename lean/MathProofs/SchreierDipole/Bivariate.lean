import MathProofs.SchreierDipole.RailCheck
import Mathlib.Data.Nat.Pairing

/-! Exact Laurent relations for two commuting automorphisms.
There is no reduction of exponents modulo the length of a table.
Common translations and powers of two can be cancelled. -/
namespace SchreierDipole.Double
open Affine

universe u
variable {F : Type u} [AddCommGroup F]

structure Space (F : Type u) [AddCommGroup F] where
  U : AddAut F
  V : AddAut F
  compat : ∀ a, U (V a) = V (U a)
  lamp : ℕ → F
  odd : Rail.Two F

namespace Space
variable (s : Space F)

def shift (j k : ℕ) : AddAut F := (j • s.U) + (k • s.V)

theorem commute (j k : ℕ) (a : F) :
    (k • s.V) ((j • s.U) a) = (j • s.U) ((k • s.V) a) := by
  have one (i : ℕ) (b : F) : s.V ((i • s.U) b) = (i • s.U) (s.V b) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [succ_nsmul']
      exact (s.compat _).symm.trans (congrArg s.U ih)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul']
    exact (congrArg s.V ih).trans (one _ _)

theorem compound (i j k l : ℕ) (a : F) :
    s.shift (i+k) (j+l) a = s.shift i j (s.shift k l a) := by
  simp only [shift,add_nsmul,AddAut.coe_add,Function.comp_apply]
  rw [s.commute k j]

def f (n : ℕ) : F :=
  s.shift (Nat.unpair (n/8)).1 (Nat.unpair (n/8)).2 (s.lamp (n%8))

end Space

abbrev Atom := ℕ × ℕ × ℕ

def code (a : Atom) : ℕ := a.1%8 + 8*Nat.pair a.2.1 a.2.2

def bump (j k : ℕ) (a : Atom) : Atom := (a.1,j+a.2.1,k+a.2.2)

theorem lookup (s : Space F) (a : Atom) :
    s.f (code a) = s.shift a.2.1 a.2.2 (s.lamp (a.1%8)) := by
  have lt : a.1%8 < 8 := Nat.mod_lt _ (by decide)
  simp only [Space.f,code,Nat.add_mul_div_left _ _ (by decide : 0 < 8),
    Nat.div_eq_of_lt lt,Nat.zero_add,Nat.unpair_pair,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt lt]

structure Poly where
  p : List Atom
  n : List Atom
  deriving Inhabited

namespace Poly
def zero : Poly := ⟨[],[]⟩
def var (i : ℕ) : Poly := ⟨[(i,2,3)],[]⟩
def row (r : Poly) : Row := ⟨r.p.map code,r.n.map code⟩
def pack (r : Poly) := r.row.pack
def val (r : Poly) (s : Space F) := r.row.val s.f
def move (r : Poly) (j k : ℕ) : Poly := ⟨r.p.map (bump j k),r.n.map (bump j k)⟩

theorem valid (r : Poly) (s : Space F) : Pack.Valid s.f r.pack (r.val s) := r.row.valid _

@[simp] theorem val_move (r : Poly) (s : Space F) (j k : ℕ) :
    (r.move j k).val s = s.shift j k (r.val s) := by
  simp [val,move,row,Row.val,List.map_map,Function.comp_def,lookup,bump,
    Space.compound,map_list_sum]

theorem val_var (s : Space F) (i : ℕ) (hi : i < 8) :
    (var i).val s = s.shift 2 3 (s.lamp i) := by
  simp [val,var,row,Row.val,lookup,Nat.mod_eq_of_lt hi]

end Poly

structure Summand where
  index : ℕ
  dx : ℕ
  dy : ℕ
  coeff : ℕ
  neg : Bool

def total (ctx : List Poly) : List Summand → Pack
  | [] => .zero
  | t::l =>
    let a := (ctx[t.index]?.getD Poly.zero).move t.dx t.dy
    let b := a.pack.times t.coeff
    (if t.neg then b.minus else b).plus (total ctx l)

def Holds (s : Space F) (ctx : List Poly) := ∀ r ∈ ctx, r.val s = 0

variable {s : Space F} {ctx : List Poly}

theorem total_valid (h : Holds s ctx) (l : List Summand) : Pack.Valid s.f (total ctx l) 0 := by
  induction l with
  | nil => exact Pack.valid_zero
  | cons t l ih =>
    have ha : (ctx[t.index]?.getD Poly.zero).val s = 0 := by
      cases e : ctx[t.index]? with
      | none => simp [Poly.zero,Poly.val,Poly.row,Row.val]
      | some a => exact h _ (List.mem_of_getElem? e)
    have hb := (((ctx[t.index]?.getD Poly.zero).move t.dx t.dy).valid s).times t.coeff
    rw [Poly.val_move,ha,map_zero,nsmul_zero] at hb
    simp only [total]
    split
    · simpa using hb.minus.plus ih
    · simpa using hb.plus ih

structure Sum where
  dx : ℕ
  dy : ℕ
  twos : ℕ
  parts : List Summand

def check (ctx : List Poly) (r : Poly) (a : Sum) : Bool :=
  ((r.move a.dx a.dy).pack.times (2^a.twos)).agrees (total ctx a.parts)

theorem cancel (s : Space F) (t : F) (j : ℕ) (h : (2^j : ℕ) • t = 0) : t = 0 := by
  induction j with
  | zero => simpa [one_nsmul] using h
  | succ j ih =>
    rw [pow_succ,mul_nsmul,two_nsmul] at h
    exact ih (s.odd _ h)

theorem sound (h : Holds s ctx) {r : Poly} {a : Sum} (ok : check ctx r a) : r.val s = 0 := by
  have e := cancel s _ a.twos
    (((r.move a.dx a.dy).valid s).times _ |>.eq (total_valid h a.parts) ok)
  rw [Poly.val_move] at e
  exact (s.shift _ _).injective (e.trans (map_zero _).symm)

end SchreierDipole.Double
