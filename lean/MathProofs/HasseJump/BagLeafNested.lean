import MathProofs.HasseJump.BagLeafPrice

/-! # Ordered separations with two sets of terminals

Both sides contain the separator. Among all separations of minimum
order, make the first side as small and the second as large as possible.
This choice is monotone for nested terminal constraints, even when only
the first minimum is extremal. This matters for reversing a tree edge.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset

abbrev Cut (n : ℕ) := Area n × Area n

variable {n : ℕ} {G : Fin n → Fin n → Bool}
  {L R P Q : Area n} {s t : Cut n}

def Below (s t : Cut n) := s.1 ⊆ t.1 ∧ t.2 ⊆ s.2

def lower (s t : Cut n) : Cut n := (s.1 ∩ t.1, s.2 ∪ t.2)

def upper (s t : Cut n) : Cut n := (s.1 ∪ t.1, s.2 ∩ t.2)

def cost (s : Cut n) := (s.1 ∩ s.2).card

/-- For directed graphs only arcs from the first open side to the
second are forbidden. Symmetry is needed only when reversing sides. -/
structure Sep (G : Fin n → Fin n → Bool) (s : Cut n) : Prop where
  cover : ∀ x, x ∈ s.1 ∨ x ∈ s.2
  edge : ∀ x y, G x y = true → x ∈ s.2 ∨ y ∈ s.1

structure Fits (G : Fin n → Fin n → Bool) (L R : Area n) (s : Cut n) : Prop where
  sep : Sep G s
  left : L ⊆ s.1
  right : R ⊆ s.2

structure Opt (G : Fin n → Fin n → Bool) (L R : Area n) (s : Cut n) : Prop where
  fits : Fits G L R s
  low : ∀ t, Fits G L R t → cost s ≤ cost t

structure First (G : Fin n → Fin n → Bool) (L R : Area n) (s : Cut n) : Prop where
  opt : Opt G L R s
  least : ∀ t, Opt G L R t → Below s t

theorem Sep.lower_sep (h : Sep G s) (k : Sep G t) : Sep G (lower s t) := by
  constructor
  · intro x
    have a := h.cover x
    have b := k.cover x
    simp only [lower, mem_inter, mem_union]
    tauto
  intro x y e
  have a := h.edge x y e
  have b := k.edge x y e
  simp only [lower, mem_inter, mem_union]
  tauto

theorem Sep.upper_sep (h : Sep G s) (k : Sep G t) : Sep G (upper s t) := by
  constructor
  · intro x
    have a := h.cover x
    have b := k.cover x
    simp only [upper, mem_inter, mem_union]
    tauto
  intro x y e
  have a := h.edge x y e
  have b := k.edge x y e
  simp only [upper, mem_inter, mem_union]
  tauto

theorem Sep.total (h : Sep G s) : s.1.card + s.2.card = n + cost s := by
  have eq : s.1 ∪ s.2 = univ :=
    eq_univ_of_forall fun x => mem_union.mpr (h.cover x)
  have count := card_union_add_card_inter s.1 s.2
  rw [eq, card_univ, Fintype.card_fin] at count
  exact count.symm

theorem cost_exchange (h : Sep G s) (k : Sep G t) :
    cost (lower s t) + cost (upper s t) = cost s + cost t := by
  have a := (h.lower_sep k).total
  have b := (h.upper_sep k).total
  have c := h.total
  have d := k.total
  have e := card_union_add_card_inter s.1 t.1
  have f := card_union_add_card_inter s.2 t.2
  change (s.1 ∩ t.1).card + (s.2 ∪ t.2).card = n + cost (lower s t) at a
  change (s.1 ∪ t.1).card + (s.2 ∩ t.2).card = n + cost (upper s t) at b
  omega

theorem Fits.swap (h : Fits G L R s) (sym : ∀ x y, G x y = G y x) :
    Fits G R L s.swap :=
  ⟨⟨fun x => (h.sep.cover x).symm, fun x y e =>
    (h.sep.edge y x ((sym y x).trans e)).symm⟩, h.right, h.left⟩

theorem cost_swap (s : Cut n) : cost s.swap = cost s :=
  congrArg Finset.card (inter_comm s.2 s.1)

theorem Opt.swap (h : Opt G L R s) (sym : ∀ x y, G x y = G y x) :
    Opt G R L s.swap := by
  refine ⟨h.fits.swap sym, fun u hu => ?_⟩
  rw [cost_swap, ← cost_swap u]
  exact h.low _ (hu.swap sym)

/-- Neither of the two exchanged separations can afford an increase. -/
theorem Opt.exchange (h : Opt G L R s) (k : Opt G P Q t)
    (l : L ⊆ P) (r : Q ⊆ R) :
    Opt G L R (lower s t) ∧ Opt G P Q (upper s t) := by
  have a : Fits G L R (lower s t) :=
    ⟨h.fits.sep.lower_sep k.fits.sep, subset_inter h.fits.left (l.trans k.fits.left),
      h.fits.right.trans subset_union_left⟩
  have b : Fits G P Q (upper s t) :=
    ⟨h.fits.sep.upper_sep k.fits.sep, k.fits.left.trans subset_union_right,
      subset_inter (r.trans h.fits.right) k.fits.right⟩
  have x := h.low _ a
  have y := k.low _ b
  have z := cost_exchange h.fits.sep k.fits.sep
  exact ⟨⟨a,fun u hu => le_trans (by omega : cost (lower s t) ≤ cost s) (h.low u hu)⟩,
    ⟨b,fun u hu => le_trans (by omega : cost (upper s t) ≤ cost t) (k.low u hu)⟩⟩

theorem First.nested (h : First G L R s) (k : Opt G P Q t)
    (l : L ⊆ P) (r : Q ⊆ R) : Below s t := by
  obtain ⟨a,b⟩ := h.least _ (h.opt.exchange k l r).1
  exact ⟨a.trans inter_subset_right, subset_union_right.trans b⟩

theorem First.opposite (h : First G L R s) (k : Opt G P Q t)
    (sym : ∀ x y, G x y = G y x) (l : L ⊆ Q) (r : P ⊆ R) :
    Below s t.swap :=
  h.nested (k.swap sym) l r

theorem First.unique (h : First G L R s) (k : First G L R t) : s = t := by
  obtain ⟨a,b⟩ := h.least _ k.opt
  obtain ⟨c,d⟩ := k.least _ h.opt
  exact Prod.ext (Subset.antisymm a c) (Subset.antisymm d b)

/-- Minimize the size of the first side among all minimum-order cuts.
Its meet with every other optimum has the same first side, hence also
the same second side by the order identity. -/
theorem exists_first (G : Fin n → Fin n → Bool) (L R : Area n) :
    ∃ s, First G L R s := by
  classical
  let all := (univ : Area n).powerset ×ˢ (univ : Area n).powerset
  have mem (s : Cut n) : s ∈ all := mem_product.mpr
    ⟨mem_powerset.mpr (subset_univ _), mem_powerset.mpr (subset_univ _)⟩
  have seed : Fits G L R (univ, univ) :=
    ⟨⟨fun _ => .inl (mem_univ _),fun _ _ _ => .inl (mem_univ _)⟩,
      subset_univ _,subset_univ _⟩
  obtain ⟨u,mu,low⟩ := exists_min_image (all.filter (Fits G L R)) cost
    ⟨_,mem_filter.mpr ⟨mem _,seed⟩⟩
  have ok : Opt G L R u :=
    ⟨(mem_filter.mp mu).2,fun v hv => low v (mem_filter.mpr ⟨mem v,hv⟩)⟩
  obtain ⟨s,ms,small⟩ := exists_min_image (all.filter (Opt G L R)) (fun v => v.1.card)
    ⟨u,mem_filter.mpr ⟨mem u,ok⟩⟩
  have a := (mem_filter.mp ms).2
  refine ⟨s,a,fun t ht => ?_⟩
  have b := (a.exchange ht (Subset.refl _) (Subset.refl _)).1
  have fst : (lower s t).1 = s.1 := eq_of_subset_of_card_le inter_subset_left
    (small _ (mem_filter.mpr ⟨mem _,b⟩))
  have snd : s.2 = (lower s t).2 := by
    refine eq_of_subset_of_card_le subset_union_left ?_
    have m := b.fits.sep.total
    rw [fst] at m
    have k := a.fits.sep.total
    have j := b.low _ a.fits
    omega
  have p : (lower s t).1 ⊆ t.1 := inter_subset_right
  have q : t.2 ⊆ (lower s t).2 := subset_union_right
  rw [fst] at p
  rw [← snd] at q
  exact ⟨p,q⟩

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
