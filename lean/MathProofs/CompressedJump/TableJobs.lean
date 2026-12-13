import MathProofs.CompressedJump.SortCost

/-! # The quotient tables, including the work inside comparators -/
namespace CompressedJump.Scheduler.Fast.RAM
open Batch Bulk
variable {α β : Type*}

open Plan Op

attribute [local instance] Scheduler.labelLT

/-- Allocate the row vector (or vector of row pointers) and initialize
all cells before the first dependency read. Use the sorted keys in
reverse, as in fill. The reverse pass only copies key pointers. -/
def tabulate [DecidableEq α] (xs : List α) (d : α → Nat) (init : β)
    (f : α → (α → β) → β) (key row : Plan) : Job (α → β) :=
  let keys := sort (fun x y => decide (d y ≤ d x)) (key ▷ key ▷ block [test]) xs
  ⟨Scheduler.fill init f keys.val,
    lengthOf xs.length ▷ block [alloc] ▷ pass xs.length (block [alloc,write,write]) ▷
    keys.plan ▷ copyList keys.val.length ▷
    pass keys.val.length (block [read,read] ▷ row ▷ block [read,write])⟩

/-- Indexed relations (two reads), type equality and comparison of
the reverse ordinal within a type. -/
def relation := block [read,read]
def labelOrder := block [read,read,read,read] ▷ relation ▷ block [test,test,logic,logic]
def makeLabel := block [alloc,write,write]
def candidate := block [read,test,branch,read,read,sub] ▷ makeLabel
def privateTest := block [read,read,read,test] ▷ labelOrder ▷ labelOrder ▷
  block [logic,logic,logic]
def depthRead := block [read,read,read,add]
def byDepth := depthRead ▷ depthRead ▷ block [test,branch] ▷ relation ▷ block [test]
def privateMax (q : Nat) :=
  pass q (candidate ▷ cons) ▷ select q privateTest ▷ tournament q byDepth
def indexScan (q : Nat) := pass q (block [test,branch,add])
def pairRow (q : Nat) :=
  block [read,read,read,read,sub,sub] ▷ makeLabel ▷ makeLabel ▷
  block [read,read,test,test,logic,branch] ▷
  indexScan q ▷ indexScan q ▷ block [test] ▷ privateMax q ▷ privateMax q ▷
  block [test,branch,test,branch,read,read] ▷ byDepth
def countAbove (q : Nat) := select q relation ▷ lengthOf q
def heightRow (q : Nat) := pass q
  (relation ▷ block [branch,read,read,add,test,branch,write])
def pairLevel := block [read,read,read,read,test,branch]
def makePairs (q : Nat) := pass q (pass q (block [alloc,write,write] ▷ cons) ▷ copyList q)

variable [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (types : List α) (L : α → Nat)

def offsets : Job (α → Nat) :=
  tabulate types (aboveCount types) 0
    (fun a t => upperMax (fun b => if a < b then t b + L b else 0) types)
    (countAbove types.length) (heightRow types.length)

def priorities (h : α → Nat) : Job (α × α → Bool) :=
  let tab := tabulate (pairs types) (meetAt h) false (row types L h)
    pairLevel (pairRow types.length)
  ⟨tab.val,makePairs types.length ▷ tab.plan⟩

def tables : Job (Data α) :=
  let h := offsets types L
  let t := priorities types L h.val
  ⟨⟨h.val,fun a b => t.val (a,b),L,total types L⟩,
    lengthOf types.length ▷ h.plan ▷ t.plan ▷
    pass types.length (block [read] ▷ cons) ▷ pass types.length (block [add]) ▷
    block [alloc,write,write,write,write]⟩

theorem tables_val : (tables types L).val = prepare types L := rfl

omit [PartialOrder α] [DecidableEq α] [DecidableLT α] in
theorem pair_count : (pairs types).length = types.length * types.length := by
  have e (xs : List α) : (xs.flatMap fun a => types.map fun b => (a,b)).length =
      xs.length * types.length := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  exact e types

end CompressedJump.Scheduler.Fast.RAM
