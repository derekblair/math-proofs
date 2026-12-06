namespace LRATK2

/-- Literal encoded as a single `Nat`:
    DIMACS `+v` (v ≥ 1) ↦ `2 * v` (even, ≥ 2);
    DIMACS `-v` (v ≥ 1) ↦ `2 * v + 1` (odd, ≥ 3).
    Values `0` and `1` never occur as DIMACS literals and serve as stream sentinels. -/
abbrev Lit := Nat

/-- Variable index of a literal (`l / 2`). -/
def Lit.var (l : Lit) : Nat := Nat.div l 2

/-- Polarity of a literal (`true` = positive/even, `false` = negative/odd). -/
def Lit.pol (l : Lit) : Bool := Nat.beq (Nat.mod l 2) 0

/-- Literal negation: `2v ↔ 2v + 1`. Uses `Nat.add`/`Nat.sub`. -/
def Lit.neg (l : Lit) : Lit :=
  Bool.casesOn (Nat.beq (Nat.mod l 2) 0) (Nat.sub l 1) (Nat.add l 1)

/-- Truth value of a literal under total assignment `σ : Nat → Bool` (spec only). -/
def Lit.eval (σ : Nat → Bool) (l : Lit) : Bool :=
  (σ (Lit.var l)) == (Lit.pol l)

abbrev Clause := List Lit
abbrev CNF    := List Clause

/-- Truth value of a clause under total assignment `σ`. -/
def Clause.eval (σ : Nat → Bool) (c : Clause) : Bool :=
  c.any (Lit.eval σ)

/-- Clause satisfaction predicate. -/
def Clause.Sat (σ : Nat → Bool) (c : Clause) : Prop :=
  Clause.eval σ c = true

/-- CNF satisfaction predicate. -/
def CNF.Sat (F : CNF) (σ : Nat → Bool) : Prop :=
  ∀ c ∈ F, Clause.Sat σ c

/-- CNF unsatisfiability predicate. -/
def CNF.Unsat (F : CNF) : Prop :=
  ¬ ∃ σ, F.Sat σ

/-- Semantic entailment of a clause by a CNF. -/
def Entails (F : CNF) (c : Clause) : Prop :=
  ∀ σ, F.Sat σ → Clause.Sat σ c

/-- LRAT proof actions (RUP-only; RAT steps are rejected by `gen_lratk2.py`). -/
inductive Action where
  | addRup   (id : Nat) (clause : Clause) (hints : List Nat)
  | del      (ids : List Nat)
  | addEmpty (id : Nat) (hints : List Nat)
  deriving DecidableEq

abbrev Proof := List Action

/-- Radix-4 `Nat`-keyed trie for the clause database. -/
inductive Trie4 (α : Type) where
  | empty
  | node (v : Option α) (c0 c1 c2 c3 : Trie4 α)

abbrev ClauseDB := Trie4 Clause

/-- Partial assignment during a single RUP check: bit `l` is 1 iff literal `l` is true. -/
abbrev BitAssign := Nat

/-- Empty partial assignment (no literals assigned). -/
def BitAssign.empty : BitAssign := 0

/-- Test whether literal `l` is set in partial assignment `a`. -/
def BitAssign.has (a : BitAssign) (l : Lit) : Bool :=
  Nat.beq (Nat.land 1 (Nat.shiftRight a l)) 1

/-- Set literal `l` in partial assignment `a`. -/
def BitAssign.add (a : BitAssign) (l : Lit) : BitAssign :=
  Nat.lor a (Nat.shiftLeft 1 l)

/-- Soundness predicate for a partial assignment with respect to total assignment `σ`. -/
def BitAssign.Sat (σ : Nat → Bool) (a : BitAssign) : Prop :=
  ∀ l : Lit, BitAssign.has a l = true → Lit.eval σ l = true

end LRATK2
