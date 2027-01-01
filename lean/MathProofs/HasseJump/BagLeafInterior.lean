import MathProofs.HasseJump.BagLeafDiscovery
import MathProofs.HasseJump.BagLeafSend

/-! # Executable closure at an interior guide bag

The ordered list of possible states is an input. An absent successor
contributes the empty row and no live slot. The same two successors
are used for the local graph, both incoming profiles and the output.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Slack Discovery

structure Config (n : ℕ) where
  graph : Fin n → Fin n → Bool
  localBag : Area n
  first : Area n
  second : Area n
  outgoing : Area n
  price : Area n → ℕ
  cap : ℕ

structure Cell (n : ℕ) where
  bag : Area n
  seen : Area n
  fst : Slot n
  snd : Slot n
  out : Head n
  deriving DecidableEq

variable {n : ℕ}

def blank : Cell n := ⟨∅,∅,none,none,.tip ∅ 0⟩

def left : Kids (Cell n) → Cell n
  | .stop => blank
  | .one x | .two x _ => x

def right : Kids (Cell n) → Cell n
  | .stop | .one _ => blank
  | .two _ y => y

def active (B S : Area n) (x : Cell n) := decide (¬ x.seen ∩ S ⊆ B)

def keep (B S : Area n) (x : Cell n) : Option (Head n) :=
  if active B S x then some x.out else none

def port (B S : Area n) (get : Cell n → Slot n) (v x y : Cell n) :=
  decide ((get x).isSome = active B S x ∧ (get y).isSome = active B S y ∧
    (∀ z ∈ (get v).toList, z.mask = B ∩ S) ∧ follows (get v) (get x) (get y) = true)

def productive (B : Area n) : Kids (Cell n) → Bool
  | .stop => true
  | .one x => decide (¬ x.seen ⊆ B)
  | .two x y => decide (¬ x.seen ⊆ B ∧ ¬ y.seen ⊆ B)

def amountOut (c : Config n) (v : Cell n) :=
  rounded (c.price (v.bag ∩ c.outgoing)) c.cap v.bag c.outgoing v.fst v.snd

def output (c : Config n) (v x y : Cell n) :=
  send c.price c.cap (v.bag ∩ c.outgoing) (amountOut c v)
    (keep v.bag c.outgoing x) (keep v.bag c.outgoing y)

def graphOK (c : Config n) (v x y : Cell n) :=
  v.bag ⊆ c.localBag ∧ v.seen = v.bag ∪ (x.seen ∪ y.seen) ∧
  allows c.graph c.localBag v.bag (x.bag,x.seen) = true ∧
  allows c.graph c.localBag v.bag (y.bag,y.seen) = true ∧ x.seen ∩ y.seen ⊆ v.bag

instance (c : Config n) (v x y : Cell n) : Decidable (graphOK c v x y) := by
  unfold graphOK
  infer_instance

def test (c : Config n) (v : Cell n) (k : Kids (Cell n)) :=
  decide (graphOK c v (left k) (right k) ∧ productive v.bag k = true ∧
    v.bag.card + load v.fst + load v.snd ≤ c.cap ∧
    port v.bag c.first Cell.fst v (left k) (right k) = true ∧
    port v.bag c.second Cell.snd v (left k) (right k) = true ∧
    v.out = output c v (left k) (right k))

def options (pool : List (Cell n)) : List (Kids (Cell n)) :=
  .stop :: (pool.map Kids.one ++ pool.flatMap fun x => pool.map (Kids.two x))

def system (c : Config n) (pool : List (Cell n)) : System (Cell n) :=
  ⟨pool.toFinset,fun v => (options pool).filter (test c v)⟩

def scan (c : Config n) (pool : List (Cell n)) :=
  Discovery.run (system c pool) pool.toFinset.card

/-- Both designated roots must be active, including on empty intersections. -/
def roots (c : Config n) (pool : List (Cell n)) (s t : Target n) :=
  (scan c pool).keys.filter fun v =>
    v.seen = c.localBag ∧ v.fst = some s ∧ v.snd = some t

variable {c : Config n} {pool : List (Cell n)} {v x y : Cell n} {k : Kids (Cell n)}
  {s t : Target n}

theorem mem_roots : v ∈ roots c pool s t ↔
    (∃ j w, Builds (system c pool) j v w) ∧
    v.seen = c.localBag ∧ v.fst = some s ∧ v.snd = some t := by
  rw [roots,mem_filter,scan]
  exact and_congr mem_run Iff.rfl

theorem fired_test (m : k ∈ (system c pool).rules v) :
    graphOK c v (left k) (right k) ∧ productive v.bag k = true ∧
    v.bag.card + load v.fst + load v.snd ≤ c.cap ∧
    port v.bag c.first Cell.fst v (left k) (right k) = true ∧
    port v.bag c.second Cell.snd v (left k) (right k) = true ∧
    v.out = output c v (left k) (right k) :=
  of_decide_eq_true (List.mem_filter.mp m).2

theorem keep_ready {B S : Area n} (ok : Ready c.price c.cap x.out) :
    ∀ h, keep B S x = some h → Ready c.price c.cap h := by
  unfold keep
  split
  · intro h eq
    cases eq
    exact ok
  simp

def rawTarget (c : Config n) (v x y : Cell n) :=
  expandAt (v.bag ∩ c.outgoing) (amountOut c v)
    ((keep v.bag c.outgoing x).map Head.target) ((keep v.bag c.outgoing y).map Head.target)

theorem output_spec (m : k ∈ (system c pool).rules v)
    (l : Ready c.price c.cap (left k).out) (r : Ready c.price c.cap (right k).out) :
    Ready c.price c.cap v.out ∧
    Raises (rawTarget c v (left k) (right k)) v.out.target ∧
    Raises v.out.target (rawTarget c v (left k) (right k)) := by
  obtain ⟨_,_,fit,_,_,eq⟩ := fired_test m
  have h := rounded_spec (S := c.outgoing) (c.price (v.bag ∩ c.outgoing)) fit
  rw [eq]
  exact send_spec (price := c.price) (C := v.bag ∩ c.outgoing) (x := keep v.bag c.outgoing (left k))
    (y := keep v.bag c.outgoing (right k)) (Nat.le_trans (Nat.le_add_right _ _) h.2.2) h.2.1
    (keep_ready (c := c) l) (keep_ready (c := c) r)

end HasseJump.Frontier.Detour.Leaf.Port.Interior
