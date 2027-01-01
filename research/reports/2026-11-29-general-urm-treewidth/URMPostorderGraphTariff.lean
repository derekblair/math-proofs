import URMPostorderGraphTyped

/-!
Count a key comparison at each visited row and a competition exactly
at a hit. Every miss scans all existing rows and increases table size
by one. Across the whole right fold, the miss contribution therefore
depends only on the final size. These are operation counts.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Tariff
open Typed
variable {K V : Type} [DecidableEq K] {t : Nat}

structure Bill (K V : Type) where
  rows : Rows K V
  tests : Nat
  hits : Nat

def misses : Nat → Nat
  | 0 => 0
  | n+1 => misses n + n

theorem twice (n : Nat) : 2 * misses n + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [misses,Nat.mul_add,Nat.succ_mul n (n+1),Nat.mul_succ n n]
    omega

variable (a : Algebra K V t)

def insert (x : K × V) : Rows K V → Bill K V
  | [] => ⟨[x],0,0⟩
  | y::ys =>
    if x.1 = y.1 then ⟨(y.1,a.best x.2 y.2)::ys,1,1⟩
    else
      let r := insert x ys
      ⟨y::r.rows,r.tests+1,r.hits⟩

def tally : Rows K V → Bill K V
  | [] => ⟨[],0,0⟩
  | x::xs =>
    let r := tally xs
    let s := insert a x r.rows
    ⟨s.rows,r.tests+s.tests,r.hits+s.hits⟩

theorem step (x : K × V) (xs : Rows K V) :
    let b := insert a x xs
    b.rows = put a x xs ∧
    ((b.hits = 0 ∧ b.tests = xs.length ∧ b.rows.length = xs.length+1) ∨
     (b.hits = 1 ∧ 1 ≤ b.tests ∧ b.tests ≤ xs.length ∧ b.rows.length = xs.length)) := by
  induction xs with
  | nil => exact ⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩
  | cons y ys ih =>
    obtain ⟨same,d⟩ := ih
    by_cases e : x.1 = y.1
    · simp only [insert,put,ite_eq_left e,List.length_cons]
      exact ⟨trivial,.inr ⟨trivial,Nat.le_refl _,by omega,trivial⟩⟩
    · simp only [insert,put,ite_eq_right e,List.length_cons]
      refine ⟨congrArg (List.cons y) same,?_⟩
      rcases d with ⟨m,k,n⟩|⟨m,_,k,n⟩
      · exact .inl ⟨m,by omega,by omega⟩
      · exact .inr ⟨m,by omega,by omega,by omega⟩

theorem bounds (xs : Rows K V) :
    let b := tally a xs
    let m := b.rows.length
    b.rows = collect a xs ∧ b.hits + m = xs.length ∧
    misses m + b.hits ≤ b.tests ∧ b.tests ≤ misses m + b.hits*m ∧
    b.tests ≤ xs.length*m := by
  induction xs with
  | nil => exact ⟨rfl,rfl,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | cons x xs ih =>
    let r := tally a xs
    let s := insert a x r.rows
    have earlier : r.rows = collect a xs ∧ r.hits + r.rows.length = xs.length ∧
        misses r.rows.length + r.hits ≤ r.tests ∧
        r.tests ≤ misses r.rows.length + r.hits*r.rows.length ∧
        r.tests ≤ xs.length*r.rows.length := ih
    have now : s.rows = put a x r.rows ∧
        ((s.hits = 0 ∧ s.tests = r.rows.length ∧ s.rows.length = r.rows.length+1) ∨
         (s.hits = 1 ∧ 1 ≤ s.tests ∧ s.tests ≤ r.rows.length ∧ s.rows.length = r.rows.length)) :=
      step a x r.rows
    obtain ⟨er,len,lo,hi,cap⟩ := earlier
    obtain ⟨es,cases'⟩ := now
    change s.rows = put a x (collect a xs) ∧
      r.hits+s.hits+s.rows.length = xs.length+1 ∧
      misses s.rows.length+(r.hits+s.hits) ≤ r.tests+s.tests ∧
      r.tests+s.tests ≤ misses s.rows.length+(r.hits+s.hits)*s.rows.length ∧
      r.tests+s.tests ≤ (xs.length+1)*s.rows.length
    refine ⟨es.trans (congrArg (put a x) er),?_⟩
    rcases cases' with ⟨m,k,n⟩|⟨m,l,k,n⟩
    · rw [m,k,n,misses,Nat.add_zero,Nat.mul_succ,Nat.succ_mul,Nat.mul_succ]
      omega
    · rw [m,n,Nat.succ_mul,Nat.succ_mul]
      omega

end URMBitRun.Graph.Tariff

#print axioms URMBitRun.Graph.Tariff.twice
#print axioms URMBitRun.Graph.Tariff.insert
#print axioms URMBitRun.Graph.Tariff.tally
#print axioms URMBitRun.Graph.Tariff.step
#print axioms URMBitRun.Graph.Tariff.bounds
