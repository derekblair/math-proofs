import MathProofs.HasseJump.BagGuideLayout
import MathProofs.HasseJump.BagSelectDisjoint

/-! # Computing the block family of a guide

At a fork take one singleton for each name new at the fork. At a tip
keep the new names together if they fit, otherwise use singletons.
Empty regions contribute no blocks. Only the empty graph needs an
empty block at the end. The selector takes just the resulting family,
so there is no need to compute a separate tree witnessing the layout.
-/

namespace HasseJump.Frontier.Detour.Guide.GuideTree
open Finset Select

variable {n b p t : ℕ} {G : Fin n → Fin n → Bool} {g : GuideTree n}
  {A B P : Area n} {L R : Finset (Area n)}

def singletons (A : Area n) : Finset (Area n) := A.image fun x => {x}

def oneBlock (A : Area n) : Finset (Area n) := if A = ∅ then ∅ else {A}

def pieces (p : ℕ) : GuideTree n → Area n → Finset (Area n)
  | .tip C, P => if (C \ P).card ≤ p then oneBlock (C \ P) else singletons (C \ P)
  | .fork C l r, P => singletons (C \ P) ∪ (pieces p l C ∪ pieces p r C)

def blocks (g : GuideTree n) (p : ℕ) : Finset (Area n) :=
  if n = 0 then {∅} else g.pieces p ∅

/-- The accounting for an intermediate region allows an empty family. -/
def Divides (G : Fin n → Fin n → Bool) (b p : ℕ) (L : Finset (Area n)) (A : Area n) :=
  (A = ∅ ∨ Layout G b L A) ∧ Select.Apart L ∧ (∀ C ∈ L, C ⊆ A ∧ C.card ≤ p) ∧ L.card ≤ A.card

theorem Divides.join (l : Divides G b p L A) (r : Divides G b p R B)
    (apart : Disjoint A B) (a : Thin G b A) (c : Thin G b B) :
    Divides G b p (L ∪ R) (A ∪ B) := by
  obtain ⟨ll, dl, sl, nl⟩ := l
  obtain ⟨lr, dr, sr, nr⟩ := r
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases ll with l | l <;> rcases lr with r | r
    · exact .inl (by rw [l, r, union_empty])
    · rw [l, empty_union]
      exact .inr (Layout.mono r subset_union_right)
    · rw [r, union_empty]
      exact .inr (Layout.mono l subset_union_left)
    exact .inr (.fork a c (Layout.mono l subset_union_left) (Layout.mono r subset_union_right))
  · intro C hc D hd ne
    rcases mem_union.mp hc with h | h <;> rcases mem_union.mp hd with k | k
    · exact dl h k ne
    · exact apart.mono (sl C h).1 (sr D k).1
    · exact apart.symm.mono (sr C h).1 (sl D k).1
    exact dr h k ne
  · intro C hc
    rcases mem_union.mp hc with h | h
    · exact ⟨(sl C h).1.trans subset_union_left, (sl C h).2⟩
    exact ⟨(sr C h).1.trans subset_union_right, (sr C h).2⟩
  rw [card_union_of_disjoint apart]
  exact (card_union_le _ _).trans (Nat.add_le_add nl nr)

theorem Divides.empty : Divides G b p ∅ ∅ := by
  simp [Divides, Select.Apart]

theorem Divides.one (small : A.card ≤ p) : Divides G b p (oneBlock A) A := by
  by_cases e : A = ∅
  · rw [oneBlock, ite_eq_left e, e]
    exact Divides.empty
  rw [oneBlock, ite_eq_right e]
  refine ⟨.inr (.leaf (mem_singleton_self _)), ?_, ?_, ?_⟩
  · intro C h D k ne
    exact (ne ((mem_singleton.mp h).trans (mem_singleton.mp k).symm)).elim
  · intro C h
    rw [mem_singleton.mp h]
    exact ⟨subset_rfl, small⟩
  rw [card_singleton]
  exact card_pos.mpr (nonempty_iff_ne_empty.mpr e)

theorem Divides.singles (pos : 1 ≤ p) (low : A.card ≤ b) :
    Divides G b p (singletons A) A := by
  induction A using Finset.induction_on with
  | empty =>
    rw [singletons, image_empty]
    exact Divides.empty
  | insert x A hx ih =>
    rw [card_insert_of_notMem hx] at low
    have first : Divides G b p (oneBlock {x}) {x} := Divides.one (by simpa using pos)
    have h := first.join (ih (by omega)) (disjoint_singleton_left.mpr hx)
      (thin_of_small (by rw [card_singleton]; omega)) (thin_of_small (by omega))
    rw [oneBlock, ite_eq_right (singleton_ne_empty _), singleton_union, singleton_union] at h
    rw [singletons, image_insert]
    exact h

theorem pieces_spec (pos : 1 ≤ p) (links : g.Linked) (size : g.Sized t p P)
    (lift : P ∩ g.names ⊆ g.bag) (edges : g.Inside G P) :
    Divides G (5*t+1) p (g.pieces p P) (g.names \ P) := by
  induction g generalizing P with
  | tip C =>
    change C.card ≤ 5*t+1 ∨ (C \ P).card ≤ p at size
    rw [pieces, names]
    by_cases fit : (C \ P).card ≤ p
    · rw [ite_eq_left fit]
      exact Divides.one fit
    rw [ite_eq_right fit]
    exact Divides.singles pos ((card_le_card sdiff_subset).trans (size.resolve_right fit))
  | fork C l r il ir =>
    obtain ⟨ll, lr, upL, upR, both⟩ := links
    obtain ⟨small, sl, sr⟩ := size
    have el : l.Inside G C := edges.child (r := r) rfl rfl lift both
    have er : r.Inside G C := edges.child (r := l)
      (by rw [GuideTree.names, union_comm l.names])
      (by rw [GuideTree.bags, union_comm l.bags]) lift (by rw [inter_comm]; exact both)
    have dh : Disjoint (l.names \ C) (r.names \ C) := by
      refine disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hx).2 ?_
      exact both (mem_inter.mpr ⟨(mem_sdiff.mp hx).1, (mem_sdiff.mp hy).1⟩)
    have kids := (il ll sl upL el).join (ir lr sr upR er) dh
      ⟨C, el.guard, small⟩ ⟨C, er.guard, small⟩
    have guard : Guards G ((l.names \ C) ∪ (r.names \ C)) C := by
      intro x hx y hy e
      rcases mem_union.mp hx with h | h
      · exact el.guard x h y (fun m => hy (mem_union_left _ m)) e
      exact er.guard x h y (fun m => hy (mem_union_right _ m)) e
    have decomp : (fork C l r).names \ P = (C \ P) ∪ ((l.names \ C) ∪ (r.names \ C)) := by
      ext x
      have hu : x ∈ P → x ∈ C ∪ (l.names ∪ r.names) → x ∈ C :=
        fun hp hm => lift (mem_inter.mpr ⟨hp, hm⟩)
      simp only [GuideTree.names, mem_sdiff, mem_union] at hu ⊢
      tauto
    rw [decomp, pieces]
    have low : (C \ P).card ≤ 5*t+1 := (card_le_card sdiff_subset).trans small
    refine (Divides.singles pos low).join kids ?_ (thin_of_small low) ⟨C, guard, small⟩
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases mem_union.mp hy with h | h <;> exact (mem_sdiff.mp h).2 (mem_sdiff.mp hx).1

/-- The computed blocks supply both the layout and the disjoint weighted split. -/
theorem Usable.blocks (h : g.Usable G t p) (all : g.names = univ) (pos : 1 ≤ p) :
    Layout G (5*t+1) (g.blocks p) univ ∧ Select.Apart (g.blocks p) ∧
      (∀ C ∈ g.blocks p, C.card ≤ p) ∧ (g.blocks p).card ≤ max n 1 := by
  have inside : g.Inside G ∅ := fun x hx y e =>
    h.2.1 x (mem_sdiff.mp hx).1 y (by rw [all]; exact mem_univ _) e
  have out := pieces_spec pos h.2.2.1 (Sized.root h.1 h.2.2.2)
    (by simp) inside
  rw [all, sdiff_empty] at out
  have count : (univ : Area n).card = n := by simp
  unfold GuideTree.blocks
  by_cases z : n = 0
  · rw [ite_eq_left z]
    have nil : (univ : Area n) = ∅ := card_eq_zero.mp (count.trans z)
    rw [nil]
    exact ⟨.leaf (mem_singleton_self _), by simp [Select.Apart], by simp, by simp⟩
  rw [ite_eq_right z]
  obtain ⟨layout, apart, size, bound⟩ := out
  refine ⟨layout.resolve_left ?_, apart, fun C m => (size C m).2, ?_⟩
  · exact fun e => z (count.symm.trans (card_eq_zero.mpr e))
  exact bound.trans (count.le.trans (le_max_left _ _))

end HasseJump.Frontier.Detour.Guide.GuideTree
