import Std
namespace FullFullReduction

inductive Tree where
  | leaf (mark : Nat)
  | fork (left right : Tree)
deriving Repr

-- There is no fork with two full children anywhere in this rooted tree.
inductive NoFullFull (full : Tree → Prop) : Tree → Prop where
  | leaf (m : Nat) : NoFullFull full (.leaf m)
  | fork {a b : Tree} (ha : NoFullFull full a) (hb : NoFullFull full b)
      (hn : ¬ (full a ∧ full b)) : NoFullFull full (.fork a b)

-- An actual first-full basal, followed by arbitrary proper attachments.
inductive Comb (full : Tree → Prop) : Tree → Prop where
  | basal {a b : Tree} (h : full (.fork a b)) (ha : ¬ full a) (hb : ¬ full b) :
      Comb full (.fork a b)
  | left {a b : Tree} (h : full (.fork a b)) (c : Comb full a)
      (hb : ¬full b) : Comb full (.fork a b)
  | right {a b : Tree} (h : full (.fork a b)) (ha : ¬full a)
      (c : Comb full b) : Comb full (.fork a b)

theorem of_no_full_full
    (notLeaf : ∀ m, ¬ full (.leaf m))
    {t : Tree} (h : NoFullFull full t) (ht : full t) : Comb full t := by
  induction h with
  | leaf m => exact False.elim (notLeaf m ht)
  | @fork a b ha hb hn ai bi =>
    classical
    by_cases A : full a
    · exact .left ht (ai A) (fun B => hn ⟨A,B⟩)
    · by_cases B : full b
      · exact .right ht A (bi B)
      · exact .basal ht A B

theorem forbids_every_shape
    (full good dirty : Tree → Prop)
    (notLeaf : ∀ m, ¬ full (.leaf m))
    (down : ∀ a b, good (.fork a b) → good a ∧ good b)
    (pairCheck : ∀ a b, good (.fork a b) → Comb full a → Comb full b → False)
    (combCheck : ∀ t, good t → Comb full t → dirty t → False)
    {t : Tree} (hg : good t) (hf : full t) (hd : dirty t) : False := by
  have opt : ∀ s : Tree, good s → NoFullFull full s := by
    intro s
    induction s with
    | leaf m => intro _; exact .leaf m
    | fork a b ai bi =>
      intro h
      obtain ⟨ga,gb⟩ := down a b h
      have A := ai ga
      have B := bi gb
      refine .fork A B ?_
      intro hfull
      exact pairCheck a b h (of_no_full_full notLeaf A hfull.1)
        (of_no_full_full notLeaf B hfull.2)
  exact combCheck t hg (of_no_full_full notLeaf (opt t hg) hf) hd

def joint {α : Type} (X Y : α → Prop)
    (add : α → α → α) (lz rz : α → α) (w : α) : Prop :=
  ∃ a b, X a ∧ Y b ∧ (w = add (lz a) (rz b) ∨ w = add (rz a) (lz b))

theorem join_mono {α : Type}
    (X Y S T : α → Prop) (add : α → α → α) (lz rz : α → α)
    (hx : ∀ a, X a → S a) (hy : ∀ b, Y b → T b)
    (w : α) : joint X Y add lz rz w → joint S T add lz rz w := by
  rintro ⟨a,b,ha,hb,h⟩
  exact ⟨a,b,hx a ha,hy b hb,h⟩

private theorem arithmetic
    (a b h x y : Nat)
    (hh : h = 1 ∨ h = 2 ∨ h = 4 ∨ h = 8 ∨ h = 16)
    (hc : (x + y) * h ≤ 256 + h)
    (ha : a ≤ x*h) (hb : b ≤ y*h)
    (aa : 32 ≤ a) (bb : 32 ≤ b) : a+b ≤ 272 ∧ a ≤ 240 ∧ b ≤ 240 := by
  rcases hh with I|I|I|I|I <;> subst h <;> omega

#print axioms forbids_every_shape
#print axioms join_mono
#print axioms arithmetic
end FullFullReduction
