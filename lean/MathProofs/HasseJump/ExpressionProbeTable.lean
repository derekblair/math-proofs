import MathProofs.HasseJump.ExpressionProbeDecision

/-! # A numerical table of shortest exchanges

A ticket stores a tag and a whole matching in which its owner is vacant.
All span tests use the original matching of this round. We prefer an old
ticket to a new arrival, and stop extending the table at the first exit.
Filtering against a fixed directory bounds storage even on arbitrary input.
-/

namespace HasseJump.Clique.Search.Probe.Table
open HasseTreedepth Param
open Cuts.Numeric (takeOut)

abbrev Tag := ℕ × Bool
abbrev Bank := List Tag
abbrev Tickets := List (Tag × Bank)
abbrev Input := Poset × List ℕ × List ℕ
abbrev Check := Poset × Bank × Tag → Bool

def tags (xs : List ℕ) : Bank := xs ×ˢ [false,true]

def free (q : Input) := tags (takeOut (List.range q.1.code.N) q.2.1)

def same (a b : Tag) := decide (a.1 = b.1) && decide (a.2 = b.2)

def clip (n : ℕ) (b : Bank) :=
  (tags (List.range n)).filter fun t => b.any (same t)

def drop (b : Bank) (t : Tag) := b.filter fun u => !same u t

def add (f : Check) (p : Poset) (b : Bank) (t : Tag) :=
  bif f (p,b,t) then b else t :: b

def seed (f : Check) (q : Input) : Bank :=
  (tags q.2.2).reverse.foldl (add f q.1) []

def start (q : Input) (b : Bank) : Tickets :=
  ((free q).filter fun t => !(b.any fun u => decide (u.1 = t.1))).map fun t => (t,b)

def exits (f : Check) (p : Poset) (b : Bank) (s : Tickets) : Tickets :=
  s.filter fun a => !f (p,b,a.1)

def swaps (f : Check) (p : Poset) (b : Bank) (s : Tickets) (x : ℕ) : List Bank :=
  ((s ×ˢ b).filter fun a =>
    decide (a.2.1 = x) && !f (p,drop b a.2,a.1.1)).map fun a =>
      a.1.1 :: drop a.1.2 a.2

def options (f : Check) (p : Poset) (b : Bank) (s : Tickets) (x : ℕ) : List Bank :=
  ((s.filter fun a => decide (a.1.1 = x)).map Prod.snd) ++ swaps f p b s x

def grow (f : Check) (q : Input) (b : Bank) (s : Tickets) : Tickets :=
  let choices := options f q.1 b s
  ((free q).filter fun t => !decide ((choices t.1).length = 0)).map fun t =>
    (t,clip q.1.code.N ((choices t.1).getD 0 []))

def tick (f : Check) (q : Input) (b : Bank) (s : Tickets) : Tickets :=
  bif decide ((exits f q.1 b s).length = 0) then grow f q b s else s

def search (f : Check) (q : Input) (b : Bank) : Tickets :=
  (tick f q b)^[q.1.code.N] (start q b)

def improve (f : Check) (q : Input) (b : Bank) : Bank :=
  let hits := exits f q.1 b (search f q b)
  let a := hits.getD 0 ((0,false),[])
  bif decide (hits.length = 0) then b else clip q.1.code.N (a.1 :: a.2)

def finish (f : Check) (q : Input) : Bank :=
  (improve f q)^[q.1.code.N] (seed f q)

def value (f : Check) (q : Input) : ℕ :=
  (finish f q).length - (q.1.code.N - q.2.1.length + q.2.2.length)

end HasseJump.Clique.Search.Probe.Table
