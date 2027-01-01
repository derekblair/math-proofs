import MathProofs.HasseJump.BagLeafManyFrame

/-! # Replacing an extra copy with its private branch in the joint tree

At one step the chosen input changes from its continuation to a fork.
The other inputs are fixed. Their names meet the private branch only in
the local bag, where the attachment test applies. The entire branch
survives, including its private bags, in the same outgoing realization.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Guide Interior Interior.Weave

variable {m n k : ℕ} {c : Site m n} {v : Label m n}
  {B C : Area n} {u : Fin m → Area n} {i : Fin m}
  {g h : Fin m → GuideTree n} {t z x y : GuideTree n} {s : Target n}

structure Joint (c : Site m n) (k : ℕ) (v : Label m n) (s : Target n) (t : GuideTree n)
    (g : Fin m → GuideTree n) (z : GuideTree n) : Prop where
  root : z.bag = v.root g
  names : z.names = v.names g
  linked : z.Linked
  realizes : Realizes c.total c.out k s z
  localKeep : Keeps t z
  kept : ∀ i, Keeps (g i) z

abbrev Merged (c : Site m n) (k : ℕ) (v : Label m n) (s : Target n) (t : GuideTree n)
    (g : Fin m → GuideTree n) := {z // Joint c k v s t g z}

def Joint.raise {r : Target n} (j : Joint c k v s t g z) (e : Raises s r) :
    Merged c k v r t g := by
  have fit := fit_lift c.total c.out k r j.linked
  exact ⟨_,fit.root.trans j.root,fit.names.trans j.names,fit.linked,
    fit_realizes e j.realizes j.linked,j.localKeep.trans fit.keeps,
    fun i => (j.kept i).trans fit.keeps⟩

theorem Face.meet (f : Face c C u) (inside : y.names ⊆ c.side i)
    (off : y.names ∩ c.adh i ⊆ B) (one : u i ∩ y.names ⊆ B) :
    region C u ∩ y.names ⊆ B := by
  intro a h
  obtain ⟨w,r⟩ := mem_inter.mp h
  by_cases loc : a ∈ c.area
  · exact off (mem_inter.mpr ⟨r,mem_inter.mpr ⟨inside r,loc⟩⟩)
  obtain ⟨j,l⟩ := (mem_region.mp w).resolve_left fun e => loc (f.sub e)
  by_cases eq : j = i
  · subst j
    exact one (mem_inter.mpr ⟨l,r⟩)
  exact (loc (c.apart j i eq (mem_inter.mpr ⟨f.inside j l,inside r⟩))).elim

theorem extend_names (sub : v.bag ⊆ v.seen) (a : g i = .fork B x y) (b : h i = x)
    (same : ∀ j, j ≠ i → h j = g j) :
    v.root g ∪ (v.names h ∪ y.names) = v.names g := by
  have member : B ∪ (x.names ∪ y.names) ⊆ v.names g := by
    have hit : (g i).names ⊆ v.names g := side_le v.seen (namesOf g) i
    rwa [a,GuideTree.names] at hit
  have l : x.names ⊆ v.names g := (subset_union_left.trans subset_union_right).trans member
  have r : y.names ⊆ v.names g := (subset_union_right.trans subset_union_right).trans member
  refine Subset.antisymm (union_subset ?_ (union_subset ?_ r)) ?_
  · intro u hu
    rcases mem_region.mp hu with p | ⟨j,p⟩
    · exact local_le _ _ (sub p)
    exact side_le _ (namesOf g) j ((g j).bag_subset_names p)
  · intro u hu
    rcases mem_region.mp hu with p | ⟨j,p⟩
    · exact local_le _ _ p
    change u ∈ (h j).names at p
    by_cases eq : j = i
    · subst j
      rw [b] at p
      exact l p
    rw [same j eq] at p
    exact side_le _ (namesOf g) j p
  intro u hu
  rcases mem_region.mp hu with p | ⟨j,p⟩
  · exact mem_union_right _ (mem_union_left _ (local_le _ _ p))
  change u ∈ (g j).names at p
  by_cases eq : j = i
  · subst j
    rw [a,GuideTree.names] at p
    rcases mem_union.mp p with q | q
    · apply mem_union_left
      apply side_le _ (rootsOf g) i
      simpa [rootsOf,a,GuideTree.bag] using q
    apply mem_union_right
    rcases mem_union.mp q with w | w
    · apply mem_union_left
      apply side_le _ (namesOf h) i
      simpa [namesOf,b] using w
    exact mem_union_right _ w
  rw [← same j eq] at p
  exact mem_union_right _ (mem_union_left _ (side_le _ (namesOf h) j p))

def Joint.extend (j : Joint c k v s t h z) (fg : Frame c k v g) (fh : Frame c k v h)
    (choice : v.root g ∈ Leaf.choices c.total c.out k s.mask (load (some s)))
    (a : g i = .fork B x y) (b : h i = x) (same : ∀ j, j ≠ i → h j = g j)
    (link : (g i).Linked) (sm : Small k y) (off : y.names ∩ c.adh i ⊆ B) :
    Merged c k v s t g := by
  rw [a] at link
  have inside : y.names ⊆ c.side i := by
    have hit : (g i).names ⊆ c.side i := fg.names.inside i
    rw [a] at hit
    exact second_sub.trans hit
  have d : B ⊆ v.root g := by
    have hit : (g i).bag ⊆ v.root g := side_le v.bag (rootsOf g) i
    rwa [a,GuideTree.bag] at hit
  have up : v.root g ∩ z.names ⊆ z.bag := by
    rw [j.root,j.names]
    refine fg.root.cross fh.names (inter_subset_left.trans (local_le _ _)) ?_
    intro l
    refine Subset.trans ?_ (side_le _ (rootsOf h) l)
    by_cases eq : l = i
    · subst l
      simp only [rootsOf,namesOf,a,b,GuideTree.bag]
      exact link.2.2.1
    simp only [rootsOf,namesOf,same l eq]
    exact inter_subset_left
  have root := fg.root.meet inside off (by rw [rootsOf,a,GuideTree.bag]; exact inter_subset_left)
  have cross : z.names ∩ y.names ⊆ B := by
    rw [j.names]
    exact fh.names.meet inside off (by rw [namesOf,b]; exact link.2.2.2.2)
  have hide : y.names ∩ c.out ⊆ B :=
    (subset_inter inter_subset_left (subset_inter (inter_subset_left.trans inside)
      (inter_subset_right.trans c.sub))).trans off
  obtain ⟨_,o,r⟩ := attach link j.realizes j.linked choice d up root cross sm hide
  refine ⟨_,o.bag,?_,o.linked,r,j.localKeep.trans o.left,?_⟩
  · rw [o.names,j.names]
    exact extend_names fg.valid.bag a b same
  intro l
  by_cases eq : l = i
  · subst l
    rw [a]
    exact o.covers d (by rw [← b]; exact j.kept i) (.refl _)
  rw [← same l eq]
  exact (j.kept l).trans o.left

end HasseJump.Frontier.Detour.Leaf.Port.Many
