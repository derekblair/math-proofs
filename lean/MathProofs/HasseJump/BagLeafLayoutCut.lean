import MathProofs.HasseJump.BagLeafNestedImprove
import MathProofs.HasseJump.BagLeafAdhesionMinor

/-! # Charging a layout cut in a piece of the improved graph

Choose one representative in each fibre. Assign a vertex on the
strict side of its representative, breaking ties on the separator
arbitrarily. The image of the original separator covers the cut in
the piece even when the endpoints of a lifted edge are not the
representatives. A binary guide fork uses at most three such covers.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset Guide Select

variable {n a b m : ℕ} {G H : Fin n → Fin n → Bool} {s : Cut n}
  {f rep : Fin n → Fin n} {U D L R : Area n}

/-- An avoiding fibre which meets the first side stays there. -/
theorem Sep.fibre (sep : Sep G s) (sym : ∀ i j, G i j = G j i)
    (con : ConnectedFibres G f) {x y v : Fin n}
    (fx : f x = v) (fy : f y = v) (start : x ∈ s.1)
    (miss : v ∉ (s.1 ∩ s.2).image f) : y ∈ s.1 := by
  refine con v (fun u => u ∈ s.1) ⟨x,mem_filter.mpr ⟨mem_univ _,fx⟩,start⟩
    ?_ y (mem_filter.mpr ⟨mem_univ _,fy⟩)
  intro i hi j _ left edge
  have e := edge.elim id (fun h => (sym i j).trans h)
  exact (sep.edge i j e).resolve_left fun p =>
    miss (mem_image.mpr ⟨i,mem_inter.mpr ⟨left,p⟩,(mem_filter.mp hi).2⟩)

theorem Sep.minor_guard (sep : Sep G s) (sym : ∀ i j, G i j = G j i)
    (model : MinorMap G H U f) (sectionF : ∀ v ∈ U, f (rep v) = v)
    (left : ∀ v ∈ D, rep v ∈ s.1) (right : ∀ v ∈ U, v ∉ D → rep v ∈ s.2) :
    Guards (induced H U) D ((s.1 ∩ s.2).image f) := by
  intro x dx y dy edge
  obtain ⟨mx,my,e⟩ := induced_iff.mp edge
  obtain ⟨i,j,fi,fj,ij⟩ := model.2 x mx y my e
  by_cases hit : x ∈ (s.1 ∩ s.2).image f
  · exact .inl hit
  right
  by_contra miss
  have l := sep.fibre sym model.1 (sectionF x mx) fi (left x dx) hit
  have off : i ∉ s.2 := fun h => hit (mem_image.mpr ⟨i,mem_inter.mpr ⟨l,h⟩,fi⟩)
  have r := sep.fibre sym model.1 fj (sectionF y my) ((sep.edge i j ij).resolve_left off) miss
  exact miss (mem_image.mpr ⟨rep y,mem_inter.mpr ⟨r,right y my dy⟩,sectionF y my⟩)

theorem expand_thin (h : Thin G a D) (le : a ≤ b) : Thin G b D := by
  obtain ⟨X,guard,small⟩ := h
  exact ⟨X,guard,small.trans le⟩

theorem thin_pair (l : Thin G a L) (r : Thin G b R) : Thin G (a+b) (L ∪ R) := by
  obtain ⟨X,gx,sx⟩ := l
  obtain ⟨Y,gy,sy⟩ := r
  refine ⟨X ∪ Y,?_,(card_union_le _ _).trans (Nat.add_le_add sx sy)⟩
  intro x hx y hy e
  rcases mem_union.mp hx with i | j
  · exact (gx x i y (fun h => hy (mem_union_left _ h)) e).imp
      (mem_union_left _) (mem_union_left _)
  exact (gy x j y (fun h => hy (mem_union_right _ h)) e).imp
    (mem_union_right _) (mem_union_right _)

theorem thin_rest (sym : ∀ i j, G i j = G j i) (d : Thin G a D) (l : Thin G b L) :
    Thin G (a+b) (D \ L) := by
  obtain ⟨X,gx,sx⟩ := d
  obtain ⟨Y,gy,sy⟩ := l
  refine ⟨X ∪ Y,?_,(card_union_le _ _).trans (Nat.add_le_add sx sy)⟩
  intro x hx y hy e
  obtain ⟨i,j⟩ := mem_sdiff.mp hx
  by_cases m : y ∈ D
  · have h : y ∈ L := by
      by_contra off
      exact hy (mem_sdiff.mpr ⟨m,off⟩)
    exact (gy y h x j ((sym y x).trans e)).symm.imp (mem_union_right _) (mem_union_right _)
  exact (gx x i y m e).imp (mem_union_left _) (mem_union_left _)

/-- Join the children first. The local block can see all three cuts. -/
theorem pack_fork (sym : ∀ i j, G i j = G j i)
    (d : Thin G a D) (l : Thin G a L) (r : Thin G a R)
    (pl : Packs G (3*a) m L) (pr : Packs G (3*a) m R)
    (sub : L ∪ R ⊆ D) (apart : Disjoint L R)
    (small : (D \ (L ∪ R)).card ≤ m) : Packs G (3*a) m D := by
  have pair := thin_pair l r
  have kids := pl.join pr apart (expand_thin l (by omega)) (expand_thin r (by omega))
  have off : Disjoint (L ∪ R) (D \ (L ∪ R)) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  have out := kids.join (Packs.block small) off (expand_thin pair (by omega))
    (expand_thin (thin_rest sym d pair) (by omega))
  rwa [union_sdiff_of_subset sub] at out

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
