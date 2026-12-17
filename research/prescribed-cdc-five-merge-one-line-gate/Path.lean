import Std
namespace RootSwitch
inductive Tree where
  | leaf (label : Nat)
  | fork (left right : Tree)
def supported (x : Nat) : Tree → Prop
  | .leaf i => x = i
  | .fork a b => supported x a ∨ supported x b
inductive Open (x : Nat) : Tree → Prop where
  | leaf : Open x (.leaf x)
  | left {a b} : Open x a → Open x (.fork a b)
  | right {a b} : Open x b → Open x (.fork a b)
theorem choose_open (x : Nat) (T : Tree) : supported x T → Open x T := by
  induction T with
  | leaf y =>
    intro h
    change x = y at h
    subst y
    exact Open.leaf
  | fork a b ia ib =>
    intro h
    cases h with
    | inl ha => exact Open.left (ia ha)
    | inr hb => exact Open.right (ib hb)
-- Given either BC stem, the one additional BC edge is the other colour,
-- and the remaining edge is A.  Encode A=false-bit color 1, B=2,C=3.
def good : Nat → Nat → Nat → Prop := fun a b c =>
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (Nat.xor a b) = c
theorem palette_steps : good 2 1 3 ∧ good 3 1 2 ∧ good 1 2 3 := by
  unfold good
  decide
#print axioms choose_open
#print axioms palette_steps
end RootSwitch
