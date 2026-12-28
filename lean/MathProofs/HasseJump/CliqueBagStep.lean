import MathProofs.HasseJump.CliqueBagCut

/-! # Passing from cut interfaces to bags

Use the union of the three interfaces at a binary node. A vertex of a
child interior cannot be carried by the other child's interface.
-/

namespace HasseJump.Clique.Biclique
open Finset

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V] [Fintype K]
  {G : V → V → Prop} {d : ℕ} {l r t : Term V K} {x : V}

theorem local_mem (h : x ∈ t.verts) : x ∈ core d t ∪ rim G d t := by
  by_cases m : x ∈ core d t
  · exact mem_union_left _ m
  exact mem_union_right _ (mem_rim.mpr (.inl ⟨h,m⟩))

theorem closed : Sealed G (core d t) (rim G d t) := by
  intro a ha b e
  by_cases m : b ∈ t.verts
  · exact local_mem m
  exact mem_union_right _ (mem_rim.mpr (.inr ⟨m,a,ha,e⟩))

theorem away (h : x ∈ core d t) : x ∉ rim G d t := by
  intro m
  rcases mem_rim.mp m with a | b
  · exact a.2 h
  · exact b.1 (mem_core.mp h).1

theorem carried (sub : l.verts ⊆ t.verts) (large : core d l ⊆ core d t) :
    rim G d l ⊆ core d t ∪ rim G d t := by
  intro v m
  rcases mem_rim.mp m with a | ⟨_,u,hu,e⟩
  · exact local_mem (sub a.1)
  · exact closed u (large hu) v e

theorem sibling (thin : Thin G d) (a : l.Twins G) (b : r.Twins G)
    (sep : ∀ z ∈ l.verts, z ∉ r.verts) (h : x ∈ core d r) : x ∉ rim G d l := by
  intro m
  rcases mem_rim.mp m with v | ⟨_,y,hy,e⟩
  · exact sep x v.1 (mem_core.mp h).1
  · exact separate thin a b sep hy h e

def limit (k d : ℕ) := 3 * (k * d)

abbrev Ready (G : V → V → Prop) (d : ℕ) (t : Term V K) :=
  Patch G (core d t) (rim G d t) (limit (Fintype.card K) d)

theorem step (symm : ∀ x y, G x y → G y x) (thin : Thin G d)
    (top : t.Twins G) (a : l.Twins G) (b : r.Twins G)
    (support : t.verts = l.verts ∪ r.verts) (sep : ∀ z ∈ l.verts, z ∉ r.verts)
    (ll : core d l ⊆ core d t) (rr : core d r ⊆ core d t)
    (left : Ready G d l) (right : Ready G d r) : Ready G d t := by
  let X := (rim G d l ∪ rim G d r) ∪ rim G d t
  have ls : l.verts ⊆ t.verts := by rw [support]; exact subset_union_left
  have rs : r.verts ⊆ t.verts := by rw [support]; exact subset_union_right
  refine combine (X := X) symm left right closed closed
    (fun x hx h => sep x (mem_core.mp hx).1 (mem_core.mp h).1) ?_ ?_
    (subset_union_left.trans subset_union_left)
    (subset_union_right.trans subset_union_left) subset_union_right ?_ ?_
  · intro x hx m
    have rev : ∀ z ∈ r.verts, z ∉ l.verts := fun z p q => sep z q p
    rcases mem_union.mp m with e | e
    · exact (mem_union.mp e).elim (away hx) (sibling thin b a rev hx)
    exact away (ll hx) e
  · intro x hx m
    rcases mem_union.mp m with e | e
    · exact (mem_union.mp e).elim (sibling thin a b sep hx) (away hx)
    exact away (rr hx) e
  · refine Subset.antisymm (union_subset
      ((union_subset ll rr).trans subset_union_left)
      (union_subset (union_subset (carried ls ll) (carried rs rr)) subset_union_right)) ?_
    intro v hv
    rcases mem_union.mp hv with m | m
    · have s := (mem_core.mp m).1
      rw [support] at s
      rcases mem_union.mp s with p | p
      · rcases mem_union.mp (local_mem (G := G) (d := d) p) with q | q
        · exact mem_union_left _ (mem_union_left _ q)
        exact mem_union_right _ (mem_union_left _ (mem_union_left _ q))
      · rcases mem_union.mp (local_mem (G := G) (d := d) p) with q | q
        · exact mem_union_left _ (mem_union_right _ q)
        exact mem_union_right _ (mem_union_left _ (mem_union_right _ q))
    exact mem_union_right _ (mem_union_right _ m)
  · have sl := rim_small thin a
    have sr := rim_small thin b
    have st := rim_small thin top
    have h := card_union_le (rim G d l) (rim G d r)
    have j := card_union_le (rim G d l ∪ rim G d r) (rim G d t)
    unfold X limit
    omega

end HasseJump.Clique.Biclique
