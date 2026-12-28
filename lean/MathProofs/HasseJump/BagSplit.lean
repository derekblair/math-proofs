import MathProofs.HasseJump.Frontier

/-! # Splitting a forest order without enlarging its bags

The unprocessed vertices form a downward closed set S. Its exterior
neighbours lie in the current bag B. Removing one maximal subtree
leaves B unchanged on the right and puts the subtree's own frontier
at the left root.
-/

namespace HasseJump.Frontier.Exact
open Finset

structure Zone {V : Type} (G : V → V → Prop) (r : V → V → Bool)
    (t : ℕ) (S B : Finset V) : Prop where
  small : B.card ≤ t+1
  sep : Disjoint S B
  down : ∀ x ∈ S, ∀ y, r y x → y ∈ S
  boundary : ∀ x ∈ S, ∀ y, y ∉ S → G x y ∨ G y x → y ∈ B

private theorem parts {V : Type} [DecidableEq V] {G : V → V → Prop}
    {S D B C : Finset V} {z : V} (dis : Disjoint S B) (sub : D ⊆ S)
    (zd : z ∈ D) (zc : z ∈ C) (cap : C ⊆ D ∪ B)
    (cross : ∀ x ∈ D, ∀ y, y ∉ D → G x y ∨ G y x → y ∈ C) :
    let A := D.erase z
    let R := S \ D
    S.card = A.card + R.card + 1 ∧ (A ∪ C) ∪ (R ∪ B) = S ∪ B ∧
      (A ∪ C) ∩ (R ∪ B) ⊆ B ∧ (∀ x ∈ (A ∪ C) ∩ B, x ∈ C) ∧
      (∀ x ∈ S ∪ B, ∀ y ∈ S ∪ B, G x y →
        (x ∈ A ∪ C ∧ y ∈ A ∪ C) ∨ (x ∈ R ∪ B ∧ y ∈ R ∪ B)) := by
  let A := D.erase z
  let R := S \ D
  have left : D ⊆ A ∪ C := by
    intro x hx
    by_cases e : x = z
    · subst x
      exact mem_union_right _ zc
    exact mem_union_left _ (mem_erase.mpr ⟨e,hx⟩)
  have right (x : V) (hx : x ∈ S ∪ B) (no : x ∉ D) : x ∈ R ∪ B :=
    (mem_union.mp hx).elim (fun m => mem_union_left _ (mem_sdiff.mpr ⟨m,no⟩))
      (fun m => mem_union_right _ m)
  have bound : A ∪ C ⊆ D ∪ B := union_subset
    (fun _ h => mem_union_left _ (mem_of_mem_erase h)) cap
  have neighbour (x : V) (hx : x ∈ D) (y : V) (e : G x y ∨ G y x) : y ∈ A ∪ C := by
    by_cases hy : y ∈ D
    · exact left hy
    exact mem_union_right _ (cross x hx y hy e)
  refine ⟨?_,Subset.antisymm ?_ ?_,?_,?_,?_⟩
  · change S.card = (D.erase z).card + (S \ D).card + 1
    rw [card_sdiff_of_subset sub]
    have := card_erase_add_one zd
    have := card_le_card sub
    omega
  · exact union_subset (bound.trans (union_subset (sub.trans subset_union_left)
      subset_union_right)) (union_subset (sdiff_subset.trans subset_union_left)
        subset_union_right)
  · intro x hx
    by_cases dx : x ∈ D
    · exact mem_union_left _ (left dx)
    exact mem_union_right _ (right x hx dx)
  · intro x hx
    obtain ⟨l,r⟩ := mem_inter.mp hx
    rcases mem_union.mp r with m | m
    · exact (mem_union.mp (bound l)).resolve_left (mem_sdiff.mp m).2
    exact m
  · intro x hx
    obtain ⟨l,b⟩ := mem_inter.mp hx
    exact (mem_union.mp l).resolve_left fun a =>
      disjoint_left.mp dis (sub (mem_of_mem_erase a)) b
  · intro x hx y hy e
    by_cases dx : x ∈ D
    · exact .inl ⟨left dx,neighbour x dx y (.inl e)⟩
    by_cases dy : y ∈ D
    · exact .inl ⟨neighbour y dy x (.inr e),left dy⟩
    exact .inr ⟨right x hx dx,right y hy dy⟩

/-- Split off a maximal subtree. The two recursive interiors together
contain exactly one fewer vertex. Each interface costs at most t+1. -/
theorem split {V : Type} [Fintype V] [DecidableEq V] {G : V → V → Prop} [DecidableRel G]
    {r : V → V → Bool} {t : ℕ} {S B : Finset V}
    (h : Frontier.Valid G r t) (zone : Zone G r t S B) (hn : S.Nonempty) :
    ∃ A R C : Finset V, Zone G r t A C ∧ Zone G r t R B ∧
      S.card = A.card + R.card + 1 ∧ (A ∪ C) ∪ (R ∪ B) = S ∪ B ∧
      (A ∪ C) ∩ (R ∪ B) ⊆ B ∧ (∀ x ∈ (A ∪ C) ∩ B, x ∈ C) ∧
      (∀ x ∈ S ∪ B, ∀ y ∈ S ∪ B, G x y →
        (x ∈ A ∪ C ∧ y ∈ A ∪ C) ∨ (x ∈ R ∪ B ∧ y ∈ R ∪ B)) := by
  obtain ⟨z,hz,mx⟩ := exists_max_image S (fun v => (below r v).card) hn
  let D := below r z
  let C := bag G r z
  have belowZ (x : V) : x ∈ D ↔ r x z := by simp [D,below]
  have zd := (belowZ z).mpr (h.1 z)
  have zc : z ∈ C := (Frontier.mem G r z z).mpr ⟨h.1 z,.inl rfl⟩
  have sub : D ⊆ S := fun x hx => zone.down z hz x ((belowZ x).mp hx)
  have strict (y : V) (zy : r z y) (ne : z ≠ y) : y ∉ S :=
    fun m => (mx y m).not_gt (below_strict G r h zy ne)
  have rise (x : V) (dx : x ∈ D) (y : V) (ny : y ∉ D) (xy : r x y) :
      r z y ∧ y ∉ S := by
    have zy := (h.2.2.2.1 x z y ((belowZ x).mp dx) xy).resolve_right
      (fun yz => ny ((belowZ y).mpr yz))
    exact ⟨zy,strict y zy (fun e => ny (e ▸ zd))⟩
  have cross (x : V) (dx : x ∈ D) (y : V) (ny : y ∉ D) (e : G x y ∨ G y x) :
      y ∈ C ∧ y ∉ S := by
    have xz := (belowZ x).mp dx
    have cmp : r x y ∨ r y x :=
      e.elim (h.2.2.2.2.1 x y) (fun a => (h.2.2.2.2.1 y x a).symm)
    have xy := cmp.resolve_right fun yx => ny ((belowZ y).mpr (h.2.1 y x z yx xz))
    obtain ⟨zy,out⟩ := rise x dx y ny xy
    exact ⟨(Frontier.mem G r z y).mpr ⟨zy,.inr ⟨x,xz,e⟩⟩,out⟩
  have cap : C ⊆ D ∪ B := by
    intro y hy
    obtain ⟨zy,w⟩ := (Frontier.mem G r z y).mp hy
    by_cases ne : z = y
    · exact mem_union_left _ (ne ▸ zd)
    obtain ⟨x,xz,e⟩ := w.resolve_left ne
    exact mem_union_right _ (zone.boundary x (zone.down z hz x xz) y (strict y zy ne) e)
  refine ⟨D.erase z,S \ D,C,⟨h.2.2.2.2.2 z,?_,?_,?_⟩,
    ⟨zone.small,zone.sep.mono_left sdiff_subset,?_,?_⟩,
    parts (G := G) zone.sep sub zd zc cap (fun x dx y ny e => (cross x dx y ny e).1)⟩
  · apply disjoint_left.mpr
    intro x hx cx
    obtain ⟨ne,dx⟩ := mem_erase.mp hx
    exact ne (h.2.2.1 x z ((belowZ x).mp dx) ((Frontier.mem G r z x).mp cx).1)
  · intro x hx y yx
    obtain ⟨ne,dx⟩ := mem_erase.mp hx
    have xz := (belowZ x).mp dx
    refine mem_erase.mpr ⟨?_,(belowZ y).mpr (h.2.1 y x z yx xz)⟩
    intro eq
    subst y
    exact ne (h.2.2.1 x z xz yx)
  · intro x hx y hy e
    by_cases eq : y = z
    · subst y
      exact zc
    exact (cross x (mem_of_mem_erase hx) y
      (fun dy => hy (mem_erase.mpr ⟨eq,dy⟩)) e).1
  · intro x hx y yx
    obtain ⟨sx,nx⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨zone.down x sx y yx,fun dy => (rise y dy x nx yx).2 sx⟩
  · intro x hx y hy e
    obtain ⟨sx,nx⟩ := mem_sdiff.mp hx
    refine zone.boundary x sx y ?_ e
    intro sy
    have dy : y ∈ D := by
      by_contra ny
      exact hy (mem_sdiff.mpr ⟨sy,ny⟩)
    exact (cross y dy x nx e.symm).2 sx

end HasseJump.Frontier.Exact
