import MathProofs.HasseJump.BagLeafArrowSound

/-! # From convex marks to the binary running intersection tests

An indexing specifies which metric positions represent the retained
tree. Only paths from a parent to a descendant and paths across the
two children are needed. Linkedness of the proposed bags is a conclusion.
-/

namespace HasseJump.Frontier.Detour.Leaf.Mark
open Finset Guide Profile.Arrow

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A : Area n}
  {g : GuideTree n} {s t : Target n} {I : Type} [DecidableEq I] {d : I → I → ℕ}
  {B : I → Area n} {f : Fin n → I → I} {i : I} {P : Finset I}

inductive Indexing (d : I → I → ℕ) (B : I → Area n) : I → Finset I → GuideTree n → Prop where
  | tip (i : I) : Indexing d B i {i} (.tip (B i))
  | fork {i u v : I} {L R : Finset I} {l r : GuideTree n} : Indexing d B u L l → Indexing d B v R r →
      (∀ x ∈ L, d i u + d u x = d i x) → (∀ x ∈ R, d i v + d v x = d i x) →
      (∀ x ∈ L, ∀ y ∈ R, d x i + d i y = d x y) →
      Indexing d B i (insert i (L ∪ R)) (.fork (B i) l r)

theorem Indexing.root (q : Indexing d B i P g) : g.bag = B i := by cases q <;> rfl

theorem Indexing.host (q : Indexing d B i P g) : ∀ x ∈ P, B x ∈ g.bags := by
  induction q with
  | tip => simp [GuideTree.bags]
  | fork _ _ _ _ _ il ir =>
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact mem_insert_self _ _
    exact mem_insert_of_mem ((mem_union.mp h).elim
      (fun m => mem_union_left _ (il _ m)) (fun m => mem_union_right _ (ir _ m)))

theorem Indexing.seen (q : Indexing d B i P g) : ∀ x ∈ g.names, ∃ j ∈ P, x ∈ B j := by
  induction q with
  | tip i => exact fun _ h => ⟨i,mem_singleton_self _,h⟩
  | fork _ _ _ _ _ il ir =>
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact ⟨_,mem_insert_self _ _,h⟩
    rcases mem_union.mp h with a | a
    · obtain ⟨j,m,b⟩ := il _ a
      exact ⟨j,mem_insert_of_mem (mem_union_left _ m),b⟩
    obtain ⟨j,m,b⟩ := ir _ a
    exact ⟨j,mem_insert_of_mem (mem_union_right _ m),b⟩

theorem Indexing.linked (q : Indexing d B i P g) (p : Rules G U A k d B f)
    (tree : Metric d) (sub : g.names ⊆ U) : g.Linked := by
  induction q with
  | tip => trivial
  | @fork i u v L R l r a b left right mid il ir =>
    have sl : l.names ⊆ U := subset_union_left.trans (subset_union_right.trans sub)
    have sr : r.names ⊆ U := subset_union_right.trans (subset_union_right.trans sub)
    refine ⟨il sl,ir sr,?_,?_,?_⟩
    · rw [a.root]
      intro x hx
      obtain ⟨m,h⟩ := mem_inter.mp hx
      obtain ⟨j,q,w⟩ := a.seen _ h
      exact p.convex tree (sl h) m w (left j q)
    · rw [b.root]
      intro x hx
      obtain ⟨m,h⟩ := mem_inter.mp hx
      obtain ⟨j,q,w⟩ := b.seen _ h
      exact p.convex tree (sr h) m w (right j q)
    intro x hx
    obtain ⟨m,h⟩ := mem_inter.mp hx
    obtain ⟨j,mj,y⟩ := a.seen _ m
    obtain ⟨z,mz,w⟩ := b.seen _ h
    exact p.convex tree (sl m) y w (mid j mj z mz)

theorem fits_subset (fit : Fits U A k s g) : g.names ⊆ U := by
  induction fit with
  | tip m => exact mem_powerset.mp (mem_filter.mp m).1
  | fork m _ _ l r => exact union_subset (mem_powerset.mp (mem_filter.mp m).1) (union_subset l r)

variable [Fintype I] [Nonempty I]

theorem Indexing.accepts (sym : ∀ x y, G x y = G y x) (q : Indexing d B i univ g)
    (tree : Metric d) (fit : Fits U A k s g) (p : Rules G U A k d B f) :
    (B i,U) ∈ raw G U A k s := by
  rw [← q.root]
  have sub := fits_subset fit
  apply p.sound sym tree fit (q.linked p tree sub) sub (fun j => q.host j (mem_univ _))
  intro x hx
  obtain ⟨j,_,m⟩ := q.seen x hx
  exact ⟨j,m⟩

theorem Indexing.root_mem (sym : ∀ x y, G x y = G y x) (q : Indexing d B i univ g)
    (tree : Metric d) (e : Expansion t s) (fit : Fits U A k s g) (p : Rules G U A k d B f) :
    B i ∈ roots G U A k t :=
  mem_image.mpr ⟨(B i,U),mem_filter.mpr ⟨e.full sym (q.accepts sym tree fit p),rfl⟩,rfl⟩

end HasseJump.Frontier.Detour.Leaf.Mark
