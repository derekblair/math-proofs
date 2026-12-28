import URMSpoolTree
import URMStreamReturnTape

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
open Returns KeyBits

inductive Mode where
  | plain
  | marked
  | unary

structure Halt where
  src : Head
  dst : Head
  cost : ℕ

/-- The observation bound is external. Each iteration tests one
source marker. After a one, the fixed mode selects either a unary
mark or a two-cell record. The payload itself never selects a branch. -/
def drive (mode : Mode) : ℕ → Head → Head → ℕ → Option Halt
  | 0, _, _, _ => none
  | i+1, p, q, n =>
    match getBit p with
    | none => none
    | some (false,r) => some ⟨r,q,n+3⟩
    | some (true,r) =>
      match mode with
      | .unary => drive mode i r (putPair true true q) (n+7)
      | .plain | .marked =>
        match getBit r with
        | none => none
        | some (x,s) =>
          match mode with
          | .plain => drive mode i s (putBit x q) (n+7)
          | _ => drive mode i s (putPair true x q) (n+9)

/-- Free cells are arbitrary at entry. The observations include
the number of cells released on the source and consumed on the
destination. The latter is extended by blanks if necessary. -/
def Matches (h : Option Halt) (ref : Transfer) (f g : List Bool) (reads writes : ℕ) :=
  ∃ r s : List Bool, h = some ⟨⟨ref.rest,r⟩,⟨ref.out,s⟩,ref.cost⟩ ∧
    r.length = f.length + reads ∧ s.length = g.length - writes

theorem plain_head (xs l f t g : List Bool) (n : ℕ) :
    let src := cells xs (false::l)
    Matches (drive .plain (xs.length+1) ⟨src,f⟩ ⟨t,g⟩ n) (turn false src t n)
      f g (2*xs.length+1) xs.length := by
  induction xs generalizing f t g n with
  | nil => exact ⟨false::f,g,rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨r,s,eq,a,d⟩ := ih (x::true::f) (x::t) g.tail (n+7)
    refine ⟨r,s,?_,?_,?_⟩
    · exact eq
    · simp only [List.length_cons] at a ⊢
      omega
    · simp only [List.length_tail,List.length_cons] at d ⊢
      omega

theorem marked_head (xs l f t g : List Bool) (n : ℕ) :
    let src := cells xs (false::l)
    Matches (drive .marked (xs.length+1) ⟨src,f⟩ ⟨t,g⟩ n) (turn true src t n)
      f g (2*xs.length+1) (2*xs.length) := by
  induction xs generalizing f t g n with
  | nil => exact ⟨false::f,g,rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨r,s,eq,a,d⟩ := ih (x::true::f) (true::x::t) g.tail.tail (n+9)
    refine ⟨r,s,?_,?_,?_⟩
    · exact eq
    · simp only [List.length_cons] at a ⊢
      omega
    · simp only [List.length_tail,List.length_cons] at d ⊢
      omega

theorem unary_head (i : ℕ) (l f t g : List Bool) (n : ℕ) :
    Matches (drive .unary (i+1) ⟨tag i l,f⟩ ⟨t,g⟩ n) (marks (tag i l) t n)
      f g (i+1) (2*i) := by
  induction i generalizing f t g n with
  | zero => exact ⟨false::f,g,rfl,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨r,s,eq,a,d⟩ := ih (true::f) (true::true::t) g.tail.tail (n+7)
    refine ⟨r,s,?_,?_,?_⟩
    · exact eq
    · simp only [List.length_cons] at a
      omega
    · simp only [List.length_tail] at d
      omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.plain_head
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.marked_head
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.unary_head
