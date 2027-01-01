import MathProofs.HasseJump.BagLeafAdhesionWidths

/-! # Collapsing connected fibres inside a guide tree

The map of names can omit values and need not be injective. A fibre
that meets a child and also reaches the parent or a sibling must
meet the incoming adhesion. This proves linkedness after applying the
map to each bag. A missing name can be restored as an isolated tip.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {P W : Area n}
  {g : GuideTree n} {f : Fin n → Fin n}

def ConnectedFibres (G : Fin n → Fin n → Bool) (f : Fin n → Fin n) : Prop :=
  ∀ y, ConnectedSet (fun a b => G a b = true) (univ.filter fun x => f x = y)

def collapseBags (f : Fin n → Fin n) : GuideTree n → GuideTree n
  | .tip U => .tip (U.image f)
  | .fork B l r => .fork (B.image f) (collapseBags f l) (collapseBags f r)

theorem collapseBags_bag (f : Fin n → Fin n) (g : GuideTree n) :
    (collapseBags f g).bag = g.bag.image f := by cases g <;> rfl

theorem collapseBags_names (f : Fin n → Fin n) (g : GuideTree n) :
    (collapseBags f g).names = g.names.image f := by
  induction g with
  | tip U => rfl
  | fork B l r il ir =>
    simp only [collapseBags,GuideTree.names,il,ir,image_union]

theorem collapseBags_bags (f : Fin n → Fin n) (g : GuideTree n) :
    (collapseBags f g).bags = g.bags.image (fun U => U.image f) := by
  induction g with
  | tip U => simp [collapseBags,GuideTree.bags]
  | fork B l r il ir =>
    simp only [collapseBags,GuideTree.bags,il,ir,image_insert,image_union]

theorem collapseBags_small (f : Fin n → Fin n) (s : Small k g) :
    Small k (collapseBags f g) := by
  intro U m
  rw [collapseBags_bags] at m
  obtain ⟨T,h,rfl⟩ := mem_image.mp m
  exact card_image_le.trans (s _ h)

/-- A name in the same fibre outside the private part forces the fibre
through the cut, even when the two names are distinct. -/
theorem ConnectedFibres.cross (con : ConnectedFibres G f) (sym : ∀ x y, G x y = G y x)
    (edges : g.Inside G P) {a b y : Fin n} (ha : a ∈ g.names)
    (out : b ∈ g.names → b ∈ P) (fa : f a = y) (fb : f b = y) :
    y ∈ (P ∩ g.names).image f := by
  by_contra miss
  have reach : b ∈ g.names := by
    refine con y (fun x => x ∈ g.names) ⟨a,mem_filter.mpr ⟨mem_univ _,fa⟩,ha⟩
      ?_ b (mem_filter.mpr ⟨mem_univ _,fb⟩)
    intro u mu v _ i e
    have off : u ∉ P := fun p => miss
      (mem_image.mpr ⟨u,mem_inter.mpr ⟨p,i⟩,(mem_filter.mp mu).2⟩)
    have hit : G u v = true := e.elim id (fun h => (sym u v).trans h)
    obtain ⟨Q,m,_,j⟩ := edges u (mem_sdiff.mpr ⟨i,off⟩) v hit
    exact GuideTree.subset_names_of_bag m j
  exact miss (mem_image.mpr ⟨b,mem_inter.mpr ⟨out reach,reach⟩,fb⟩)

theorem collapseBags_linked (sym : ∀ x y, G x y = G y x) (con : ConnectedFibres G f)
    (link : g.Linked) (lift : P ∩ g.names ⊆ g.bag) (edges : g.Inside G P) :
    (collapseBags f g).Linked := by
  induction g generalizing P with
  | tip U => trivial
  | fork B l r il ir =>
    obtain ⟨ll,lr,ul,ur,meet⟩ := link
    have el : l.Inside G B := edges.child (r := r) rfl rfl lift meet
    have er : r.Inside G B := edges.child (r := l)
      (by rw [GuideTree.names,union_comm l.names])
      (by rw [GuideTree.bags,union_comm l.bags]) lift (by rw [inter_comm]; exact meet)
    have up (t : GuideTree n) (e : t.Inside G B) (u : B ∩ t.names ⊆ t.bag) :
        B.image f ∩ t.names.image f ⊆ t.bag.image f := by
      intro y m
      obtain ⟨i,j⟩ := mem_inter.mp m
      obtain ⟨a,ha,fa⟩ := mem_image.mp j
      obtain ⟨b,hb,fb⟩ := mem_image.mp i
      exact image_subset_image u (con.cross sym e ha (fun _ => hb) fa fb)
    rw [collapseBags,GuideTree.Linked,collapseBags_names,collapseBags_names,
      collapseBags_bag,collapseBags_bag]
    refine ⟨il ll ul el,ir lr ur er,up l el ul,up r er ur,?_⟩
    intro y m
    obtain ⟨i,j⟩ := mem_inter.mp m
    obtain ⟨a,ha,fa⟩ := mem_image.mp i
    obtain ⟨b,hb,fb⟩ := mem_image.mp j
    exact image_subset_image inter_subset_left
      (con.cross sym el ha (fun h => meet (mem_inter.mpr ⟨h,hb⟩)) fa fb)

theorem restore_isolates (link : g.Linked) (small : Small k g) (U : Area n) :
    ∃ t : GuideTree n, t.Linked ∧ t.names = g.names ∪ U ∧ Small k t ∧ g.bags ⊆ t.bags := by
  induction U using Finset.induction_on with
  | empty => exact ⟨g,link,(union_empty _).symm,small,subset_rfl⟩
  | insert x A _ ih =>
    obtain ⟨t,l,names,s,sub⟩ := ih
    rw [union_insert,names.symm]
    by_cases m : x ∈ t.names
    · exact ⟨t,l,(insert_eq_of_mem m).symm,s,sub⟩
    refine ⟨.fork ∅ (.tip {x}) t,?_,?_,?_,?_⟩
    · refine ⟨trivial,l,by simp,by simp,?_⟩
      simp [GuideTree.names,m]
    · simp [GuideTree.names]
    · exact small_fork.mpr ⟨by simp,small_tip.mpr (by simp),s⟩
    exact fun _ h => mem_insert_of_mem (mem_union_right _ (sub h))

end HasseJump.Frontier.Detour.Leaf
