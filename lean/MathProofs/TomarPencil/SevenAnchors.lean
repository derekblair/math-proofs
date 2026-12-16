import MathProofs.TomarPencil.FiveAnchors

/-! With seven vertices specified the remaining candidates form a
single deterministic test. No vertices need to be enumerated at the
last five anchors. -/
namespace TomarPencil.TD.Skeleton
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L} {S : T.Skeleton}
  {U V : Finset P} {o : P} {t l m : L} {R B : Finset L} {F G : Finset (Finset L)}

def firstSeven (S : T.Skeleton) (U V : Finset P) (o : P) (t : L) :=
  S.anchors o \ S.lastFive U V o t

theorem five_split (a : o ∈ S.axisPts) (u : U ∈ S.cols)
    (v : V ∈ S.cols) (n : U ≠ V) (g : t ∈ S.bundle V o) :
    S.lastFive U V o t ⊆ S.anchors o ∧ (S.lastFive U V o t).card = 5 ∧
      t ∈ S.firstSeven U V o t ∧ (S.firstSeven U V o t).card = 7 := by
  have sub : S.lastFive U V o t ⊆ S.anchors o := by
    intro m i
    rcases mem_union.mp i with i|i
    · exact mem_biUnion.mpr ⟨U,u,i⟩
    exact mem_biUnion.mpr ⟨V,v,(mem_erase.mp i).2⟩
  have d : Disjoint (S.bundle U o) ((S.bundle V o).erase t) :=
    disjoint_left.mpr fun _ i j => S.split_blocks u v n a i (mem_erase.mp j).2 rfl
  have count : (S.lastFive U V o t).card = 5 := by
    rw [lastFive,card_union_of_disjoint d,card_erase_of_mem g,S.bundle_card u a,S.bundle_card v a]
  refine ⟨sub,count,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨V,v,g⟩,?_⟩,?_⟩
  · intro j
    rcases mem_union.mp j with i|i
    · exact S.split_blocks u v n a i g rfl
    exact (mem_erase.mp i).1 rfl
  rw [firstSeven,card_sdiff_of_subset sub,S.twelve a,count]

def fill (S : T.Skeleton) (G : Finset (Finset L)) :=
  G ∪ S.candidates.filter fun B => Disjoint (pairsOf (S.complete B)) (S.used G)

def Seven (S : T.Skeleton) (U V : Finset P) (o : P) (t : L) (F : Finset (Finset L)) : Prop :=
  ∃ f : L → Finset (Finset L), f t = F ∧
    (∀ s ∈ S.firstSeven U V o t, S.Vertex s (f s)) ∧
    let A := S.fill ((S.firstSeven U V o t).biUnion f)
    S.Separate A ∧ A.card = 108

theorem Separate.total (sep : S.Separate G) (sub : G ⊆ S.candidates) :
    S.used G ⊆ S.targets ∧ (S.used G).card = G.card * 90 := by
  have d : (↑G : Set (Finset L)).PairwiseDisjoint (fun R => pairsOf (S.complete R)) :=
    fun _ i _ j n => disjoint_left.mpr fun _ p q => n (sep _ i _ j _ p q)
  have size (R) (r : R ∈ G) : (pairsOf (S.complete R)).card = 90 := by
    have e := pairs_count (S.complete R)
    rw [(mem_filter.mp (sub r)).2.1] at e
    omega
  exact ⟨biUnion_subset.mpr fun _ i => (mem_filter.mp (sub i)).2.2,by
    rw [used,card_biUnion d,sum_congr rfl size,sum_const,smul_eq_mul]⟩

theorem Separate.fill_eq (sep : S.Separate G) (sub : G ⊆ S.candidates)
    (all : S.used G = S.targets) (fg : F ⊆ G)
    (a : o ∈ S.axisPts) (u : U ∈ S.cols) (v : V ∈ S.cols) (g : t ∈ S.bundle V o)
    (rem : ∀ B ∈ G \ F, ∃ s ∈ S.lastFive U V o t, s ∈ S.complete B) :
    S.fill F = G := by
  have inside : G \ F ⊆ G := sdiff_subset
  have se : S.Separate (G \ F) := fun _ i _ j => sep _ (inside i) _ (inside j)
  apply Subset.antisymm
  · apply union_subset fg
    intro B b
    obtain ⟨r,d⟩ := mem_filter.mp b
    refine inside (se.forced (inside.trans sub) a u v g rem r ?_)
    intro p h
    have i : p ∈ S.used G := all.symm ▸ (mem_filter.mp r).2.2 h
    obtain ⟨A,k,z⟩ := mem_biUnion.mp i
    exact mem_biUnion.mpr ⟨A,mem_sdiff.mpr ⟨k,fun j =>
      disjoint_left.mp d h (mem_biUnion.mpr ⟨A,j,z⟩)⟩,z⟩
  intro B b
  by_cases i : B ∈ F
  · exact mem_union_left _ i
  refine mem_union_right _ (mem_filter.mpr ⟨sub b,disjoint_left.mpr ?_⟩)
  intro p h j
  obtain ⟨A,k,z⟩ := mem_biUnion.mp j
  exact i ((sep _ b _ (fg k) p h z).symm ▸ k)

theorem Clique.seven (c : S.Clique o t F) (a : o ∈ S.axisPts) (u : U ∈ S.cols)
    (v : V ∈ S.cols) (g : t ∈ S.bundle V o) : S.Seven U V o t F := by
  obtain ⟨f,e,vertices,d⟩ := c
  let G := (S.anchors o).biUnion f
  let H := (S.firstSeven U V o t).biUnion f
  have sub : G ⊆ S.candidates := biUnion_subset.mpr fun _ i => (vertices _ i).1
  have se : S.Separate G := by
    intro B b C j p k l
    obtain ⟨x,i,r⟩ := mem_biUnion.mp b
    obtain ⟨y,m,s⟩ := mem_biUnion.mp j
    by_cases z : x = y
    · subst y
      exact (vertices _ i).2.2.1 _ r _ s p k l
    exact (disjoint_left.mp (d x i y m z) (mem_biUnion.mpr ⟨B,r,k⟩)
      (mem_biUnion.mpr ⟨C,s,l⟩)).elim
  have all : S.used G = S.targets := by
    rw [← Clique.covers_at a vertices d]
    simp only [G,used,biUnion_biUnion]
  have hg : H ⊆ G := by
    intro B b
    obtain ⟨x,i,k⟩ := mem_biUnion.mp b
    exact mem_biUnion.mpr ⟨x,(mem_sdiff.mp i).1,k⟩
  have rem (B) (b : B ∈ G \ H) : ∃ s ∈ S.lastFive U V o t, s ∈ S.complete B := by
    obtain ⟨x,i,k⟩ := mem_biUnion.mp (mem_sdiff.mp b).1
    refine ⟨x,?_,(vertices _ i).2.2.2.1 _ k⟩
    exact Classical.byContradiction fun n =>
      (mem_sdiff.mp b).2 (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨i,n⟩,k⟩)
  refine ⟨f,e,fun s h => vertices s (mem_sdiff.mp h).1,?_⟩
  change S.Separate (S.fill H) ∧ (S.fill H).card = 108
  rw [se.fill_eq sub all hg a u v g rem]
  have z := (se.total sub).2
  rw [all,S.targets_card] at z
  exact ⟨se,by omega⟩

theorem Seven.clique (c : S.Seven U V o t F) (a : o ∈ S.axisPts) (u : U ∈ S.cols)
    (v : V ∈ S.cols) (n : U ≠ V) (g : t ∈ S.bundle V o) : S.Clique o t F := by
  classical
  obtain ⟨f,e,vertices,z⟩ := c
  let G := (S.firstSeven U V o t).biUnion f
  have key := (five_split a u v n g).2.2.1
  have mem : t ∈ S.anchors o := (mem_sdiff.mp key).1
  have vertex : S.Vertex t F := e ▸ vertices _ key
  have fg : F ⊆ S.fill G := fun R r =>
    mem_union_left _ (mem_biUnion.mpr ⟨t,key,e.symm ▸ r⟩)
  have sub : S.fill G ⊆ S.candidates := union_subset
    (biUnion_subset.mpr fun _ i => (vertices _ i).1) (filter_subset _ _)
  obtain ⟨sep,sz⟩ : S.Separate (S.fill G) ∧ (S.fill G).card = 108 := z
  obtain ⟨b,h⟩ := sep.total sub
  have eq := eq_of_subset_of_card_le b (by rw [h,sz,S.targets_card])
  let pivot : ExactCover.Pivot (L × L) := fun _ i => ⟨i.choose,i.choose_spec⟩
  refine clique_of_success a mem vertex (afterNine_nonempty sub sz.le sep ?_ fg vertex.2.1 pivot)
  intro p i
  exact mem_biUnion.mp (eq.symm ▸ i : p ∈ S.used (S.fill G))

end TomarPencil.TD.Skeleton
