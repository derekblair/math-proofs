import MathProofs.HasseJump.BagLeafMajority
import MathProofs.HasseJump.BagGuideCover

/-! # Deleting endpoints and charging a linked bag

For a descendant side D and adhesion S, delete Z in the whole graph.
Both the starts and the ends of the forbidden walks must survive. A
reachable shore supplies exactly the guarded cut needed for linkedness.
When the mask is already in the bag, only additional deletions count.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price
open Finset Select Slack

variable {n : ℕ} {G : Fin n → Fin n → Bool} {D S Z X W L : Area n}

/-- No surviving private name can reach a surviving exterior name. -/
def Blocks (G : Fin n → Fin n → Bool) (D S Z : Area n) :=
  ∀ x ∈ (D \ S) \ Z, ∀ y ∈ (univ \ D) \ Z, ¬ Link G (univ \ Z) x y

/-- The surviving source side, with the deleted names kept separate. -/
structure Side (G : Fin n → Fin n → Bool) (D S Z L : Area n) : Prop where
  start : (D \ S) \ Z ⊆ L
  region : L ⊆ D \ Z
  closed : ∀ x ∈ L, ∀ y ∉ L, G x y = true → y ∈ Z

theorem Side.guard (h : Side G D S Z L) : Guards G L Z :=
  fun x hx y hy e => Or.inr (h.closed x hx y hy e)

theorem Side.blocks (h : Side G D S Z L) : Blocks G D S Z := by
  intro x hx y hy
  exact Guide.Guards.separate h.guard (h.start hx)
    (fun m => (mem_sdiff.mp (mem_sdiff.mp hy).1).2 (mem_sdiff.mp (h.region m)).1)
    (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2

theorem Blocks.side (h : Blocks G D S Z) : ∃ L, Side G D S Z L := by
  let L := ((D \ S) \ Z).biUnion fun a => sideOf G univ Z a
  refine ⟨L,?_,?_,?_⟩
  · exact fun a ma => mem_biUnion.mpr ⟨a,ma,Detour.mem_sideOf.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp ma).2⟩,.inl rfl⟩⟩
  · intro x mx
    obtain ⟨a,ma,m⟩ := mem_biUnion.mp mx
    obtain ⟨allowed,rel⟩ := Detour.mem_sideOf.mp m
    refine mem_sdiff.mpr ⟨?_,(mem_sdiff.mp allowed).2⟩
    rcases rel with rfl | link
    · exact (mem_sdiff.mp (mem_sdiff.mp ma).1).1
    by_contra out
    exact h a ma x (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,out⟩,
      (mem_sdiff.mp allowed).2⟩) link
  intro x mx y hy e
  by_contra off
  obtain ⟨a,ma,m⟩ := mem_biUnion.mp mx
  refine hy (mem_biUnion.mpr ⟨a,ma,Detour.mem_sideOf.mpr
    ⟨mem_sdiff.mpr ⟨mem_univ _,off⟩,.inr ?_⟩⟩)
  obtain ⟨allowed,eq | link⟩ := Detour.mem_sideOf.mp m
  · subst x
    exact Link.edge e
  exact link.trans (Link.edge e) allowed

theorem Blocks.more (h : Blocks G D S Z) (sub : Z ⊆ X) : Blocks G D S X := by
  have shrink (T : Area n) : T \ X ⊆ T \ Z := fun _ m =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,fun i => (mem_sdiff.mp m).2 (sub i)⟩
  exact fun x mx y my l => h x (shrink _ mx) y (shrink _ my) (l.mono (shrink _))

theorem Blocks.flip (h : Blocks G D S Z) (sym : ∀ x y, G x y = G y x)
    : Blocks G ((univ \ D) ∪ S) S Z := by
  intro x mx y my link
  obtain ⟨a,b⟩ := mem_sdiff.mp (mem_sdiff.mp mx).1
  have miss := (mem_sdiff.mp (mem_sdiff.mp my).1).2
  have inside : y ∈ D := by
    by_contra out
    exact miss (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,out⟩))
  exact h y (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨inside,fun m => miss (mem_union_right _ m)⟩,
    (mem_sdiff.mp my).2⟩) x (mem_sdiff.mpr ⟨(mem_union.mp a).resolve_right b,
    (mem_sdiff.mp mx).2⟩) (link.flip sym)

theorem adhesion_blocks (cut : Guards G D S) : Blocks G D S S := by
  intro x mx y my
  exact Guide.Guards.separate cut (mem_sdiff.mp (mem_sdiff.mp mx).1).1
    (mem_sdiff.mp (mem_sdiff.mp my).1).2 (mem_sdiff.mp mx).2 (mem_sdiff.mp my).2

/-- Recover the ordered separation used by the local majority rule. -/
theorem Blocks.ordered {C : Area n} (h : Blocks G D S (C ∪ X)) (mask : C ⊆ S) :
    ∃ F, Slack.Separates G D S C F X := by
  obtain ⟨L,s⟩ := h.side
  refine ⟨L,s.guard,?_,fun _ m => mem_union_left _ (mem_sdiff.mp (s.region m)).1⟩
  intro x mx
  by_cases hit : x ∈ X
  · exact mem_union_right _ hit
  exact mem_union_left _ (s.start (mem_sdiff.mpr ⟨mx,fun m =>
    (mem_union.mp m).elim (fun t => (mem_sdiff.mp mx).2 (mask t)) hit⟩))

theorem blocks_of_ordered {C F : Area n} (h : Slack.Separates G D S C F X) :
    Blocks G D S (C ∪ X) := by
  obtain ⟨cut,left,right⟩ := h
  intro x mx y my
  obtain ⟨a,b⟩ := mem_sdiff.mp mx
  obtain ⟨c,d⟩ := mem_sdiff.mp my
  refine Guide.Guards.separate cut ?_ ?_ b d
  · exact (mem_union.mp (left a)).resolve_right (fun m => b (mem_union_right _ m))
  exact fun m => (mem_union.mp (right m)).elim (mem_sdiff.mp c).2
    (fun t => d (mem_union_right _ t))

theorem Blocks.charge (h : Blocks G D S ((W ∩ S) ∪ X))
    (linked : OpenLinked G W) (sub : S ⊆ D) :
    min (amount W D S) (W \ D).card ≤ X.card := by
  obtain ⟨_,sep⟩ := h.ordered inter_subset_right
  rcases smaller_le linked sub sep with left | right
  · exact (min_le_left _ _).trans left
  exact (min_le_right _ _).trans right

end HasseJump.Frontier.Detour.Leaf.Port.Price
