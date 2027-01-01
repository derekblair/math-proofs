import MathProofs.HasseJump.BagLeafLayoutPressure
import MathProofs.HasseJump.BagLeafLayoutStop

/-! # Almost-clique cuts survive improvement at the true width

If a new edge crossed two old components outside the cut, both
components would need more than k neighbours in the cut. Dropping
one exception leaves k clique neighbours for each. The contact
bound excludes the new edge, regardless of the size of the cut.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset Select Improve

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {S E C D : Area n}
  {x y : Fin n}

def boundary (G : Fin n → Fin n → Bool) (S C : Area n) :=
  S.filter fun z => ∃ i ∈ C, G i z = true

theorem costly_boundary (mx : x ∈ univ \ S) (my : y ∈ univ \ S)
    (outside : y ∉ liveSide G (univ \ S) x) (e : improve G k x y = true) :
    k < (boundary G S (liveSide G (univ \ S) x)).card := by
  let C := liveSide G (univ \ S) x
  let B := boundary G S C
  by_contra! small
  have gap : Gap G k y x (C ∪ B) C := by
    refine ⟨fun m => (mem_sdiff.mp my).2
      (mem_filter.mp ((mem_union.mp m).resolve_left outside)).1,
      (mem_liveSide mx).mpr ⟨mx,.inl rfl⟩,?_,?_⟩
    · intro i mi z iz
      by_cases m : z ∈ S
      · exact mem_union_right _ (mem_filter.mpr ⟨m,i,mi,iz⟩)
      have mz : z ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,m⟩
      obtain ⟨_,eq⟩ := (mem_liveSide mx).mp mi
      rcases eq with eq | h
      · exact mem_union_left _ ((mem_liveSide mx).mpr ⟨mz,.inr (.edge (eq ▸ iz))⟩)
      exact mem_union_left _ ((mem_liveSide mx).mpr
        ⟨mz,.inr (h.trans (.edge iz) ((mem_liveSide mx).mp mi).1)⟩)
    have sub : (C ∪ B) \ C ⊆ B := fun _ h =>
      (mem_union.mp (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2
    exact (card_le_card sub).trans small
  exact gap.out (gap.preserve.closed x gap.inside y e)

theorem many_contacts (large : k < (boundary G S C).card) (size : E.card ≤ 1) :
    k ≤ (boundary G S C \ E).card := by
  have bound := card_le_card (show boundary G S C ⊆ (boundary G S C \ E) ∪ E from by
    intro i mi
    by_cases m : i ∈ E
    · exact mem_union_right _ m
    exact mem_union_left _ (mem_sdiff.mpr ⟨mi,m⟩))
  have upper := bound.trans (card_union_le _ _)
  omega

theorem almost_block (sym : ∀ i j, G i j = G j i)
    (w : TreewidthLE (fun u v => G u v = true) k)
    (h : Almost (improve G k) S) (mx : x ∈ univ \ S) (my : y ∈ univ \ S)
    (apart : Disjoint (liveSide G (univ \ S) x) (liveSide G (univ \ S) y))
    (e : improve G k x y = true) : False := by
  obtain ⟨E,_,size,cl⟩ := h
  let C := liveSide G (univ \ S) x
  let D := liveSide G (univ \ S) y
  let A := boundary G S C \ E
  let B := boundary G S D \ E
  have cx : x ∈ C := (mem_liveSide mx).mpr ⟨mx,.inl rfl⟩
  have dy : y ∈ D := (mem_liveSide my).mpr ⟨my,.inl rfl⟩
  have largeA : k ≤ A.card := many_contacts
    (costly_boundary mx my (disjoint_right.mp apart dy) e) size
  have largeB : k ≤ B.card := many_contacts
    (costly_boundary my mx (disjoint_left.mp apart cx) ((improve_sym sym y x).trans e)) size
  have sub : A ∪ B ⊆ S \ E := by
    intro v mv
    rcases mem_union.mp mv with a | b
    · obtain ⟨m,t⟩ := mem_sdiff.mp a
      exact mem_sdiff.mpr ⟨(mem_filter.mp m).1,t⟩
    obtain ⟨m,t⟩ := mem_sdiff.mp b
    exact mem_sdiff.mpr ⟨(mem_filter.mp m).1,t⟩
  have clique : CompleteSet (improve G k) (A ∪ B) := by
    intro i mi j mj ne
    obtain ⟨si,oi⟩ := mem_sdiff.mp (sub mi)
    obtain ⟨sj,oj⟩ := mem_sdiff.mp (sub mj)
    exact cl i si j sj ne oi oj
  have upgrade (v : Fin n) (mv : v ∈ univ \ S) :
      ConnectedSet (fun i j => improve G k i j = true) (liveSide G (univ \ S) v) := by
    intro P start closed
    exact live_connected sym mv P start (fun i mi j mj pi edge => closed i mi j mj pi
      (edge.imp (fun t => improve_iff.mpr (.inl t)) (fun t => improve_iff.mpr (.inl t))))
  have off : Disjoint (C ∪ D) (A ∪ B) := by
    refine disjoint_left.mpr fun i mi m => ?_
    have si := (mem_sdiff.mp (sub m)).1
    rcases mem_union.mp mi with c | d
    · exact (mem_sdiff.mp ((mem_liveSide mx).mp c).1).2 si
    exact (mem_sdiff.mp ((mem_liveSide my).mp d).1).2 si
  have touch (L : Area n) : Contacts (improve G k) L (boundary G S L \ E) := by
    intro i mi
    obtain ⟨u,mu,edge⟩ := (mem_filter.mp (mem_sdiff.mp mi).1).2
    exact ⟨u,mu,improve_iff.mpr (.inl edge)⟩
  exact contact_conflict (improve_sym sym) (improve_width.mpr w) clique
    (upgrade x mx) (upgrade y my) cx dy e apart off (touch C) (touch D) largeA largeB

theorem Almost.preserve (h : Almost (improve G k) S)
    (sym : ∀ i j, G i j = G j i) (w : TreewidthLE (fun u v => G u v = true) k)
    (cut : Guards G D S) : Guards (improve G k) D S := by
  intro i mi j mj edge
  by_cases si : i ∈ S
  · exact .inl si
  right
  by_contra sj
  have ai : i ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,si⟩
  have aj : j ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,sj⟩
  apply almost_block sym w h ai aj _ edge
  apply live_apart sym ai aj
  intro eq
  have m : j ∈ liveSide G (univ \ S) i := eq.symm ▸ (mem_liveSide aj).mpr ⟨aj,.inl rfl⟩
  exact Guide.Guards.separate cut mi mj si sj
    (((mem_liveSide ai).mp m).2.resolve_left (fun same => mj (same.symm ▸ mi)))

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
