import MathProofs.HasseJump.BagSelectMinimum
import MathProofs.HasseJump.BagSelectCopies

/-! # Splitting a rooted decomposition at a deficient root

Every name below a node but absent from its bag avoids the root.
This is the region needed by the exchange argument. At every old
position we compare both new bags, counting occurrences separately.
The joining bag is smaller than the old root.
-/

namespace HasseJump.Frontier.Detour.Select.Fatness
open Finset Guide

variable {n : ℕ} {G : Fin n → Fin n → Bool} {g u : GuideTree n} {W : Area n}

theorem below_root (links : g.Linked) (edges : g.Inside G g.bag)
    (atRoot : W ∩ g.names ⊆ g.bag) {q : List Bool} (pos : g.at q = some u) :
    Guards G (u.names \ u.bag) u.bag ∧ Disjoint W (u.names \ u.bag) := by
  induction q generalizing g with
  | nil =>
    rw [GuideTree.at_nil] at pos
    obtain rfl := Option.some.inj pos
    exact ⟨edges.guard, disjoint_left.mpr fun _ x y =>
      (mem_sdiff.mp y).2 (atRoot (mem_inter.mpr ⟨x,(mem_sdiff.mp y).1⟩))⟩
  | cons b q ih =>
    cases g with
    | tip => simp at pos
    | fork Z l r =>
      obtain ⟨ll, lr, liftL, liftR, both⟩ := links
      have child (v : GuideTree n) (lv : v.Linked) (ev : v.Inside G Z)
          (up : Z ∩ v.names ⊆ v.bag) (inc : v.names ⊆ (GuideTree.fork Z l r).names)
          (p : v.at q = some u) : Guards G (u.names \ u.bag) u.bag ∧ Disjoint W (u.names \ u.bag) := by
        refine ih lv ?_ ?_ p
        · intro x hx
          obtain ⟨m,off⟩ := mem_sdiff.mp hx
          exact ev x (mem_sdiff.mpr ⟨m,fun z => off (up (mem_inter.mpr ⟨z,m⟩))⟩)
        intro x hx
        obtain ⟨w,m⟩ := mem_inter.mp hx
        exact up (mem_inter.mpr ⟨atRoot (mem_inter.mpr ⟨w,inc m⟩),m⟩)
      cases b with
      | false =>
        exact child l ll (edges.child (r := r) rfl rfl inter_subset_left both) liftL
          (fun _ h => mem_union_right _ (mem_union_left _ h)) pos
      | true =>
        exact child r lr (edges.child (r := l)
          (by rw [GuideTree.names, union_comm l.names])
          (by rw [GuideTree.bags, union_comm l.bags]) inter_subset_left (by rw [inter_comm]; exact both))
          liftR (fun _ h => mem_union_right _ (mem_union_right _ h)) pos

def additions (X : Area n) (u : GuideTree n) := X ∩ (u.names \ u.bag)

theorem copy_size (D X : Area n) (u : GuideTree n) :
    (copy D X u).bag.card =
      ((u.bag ∩ D) \ X).card + (u.bag ∩ X).card + (additions X u).card := by
  have eq : (copy D X u).bag = (((u.bag ∩ D) \ X) ∪ (u.bag ∩ X)) ∪ additions X u := by
    rw [copy_bag]
    ext x
    have sub : x ∈ u.bag → x ∈ u.names := fun h => u.bag_subset_names h
    simp only [additions, mem_union, mem_inter, mem_sdiff]
    tauto
  rw [eq, card_union_of_disjoint, card_union_of_disjoint]
  · exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_inter.mp b).2
  exact disjoint_right.mpr fun _ h k => (mem_sdiff.mp (mem_inter.mp h).2).2
    ((mem_union.mp k).elim (fun m => (mem_inter.mp (mem_sdiff.mp m).1).1) (fun m => (mem_inter.mp m).1))

/-- The two copies cover the graph after joining. Ties force the other
copy below the root size, and at the root there are no ties. -/
theorem split_root (sym : ∀ x y, G x y = G y x) (links : g.Linked) (all : g.names = univ)
    (edges : g.Covers G) (bad : ¬ OpenLinked G g.bag) :
    ∃ D X, (joined D X g).Linked ∧ (joined D X g).names = univ ∧ (joined D X g).Covers G ∧
      X.card < g.bag.card ∧
      (copy D X g).bag.card < g.bag.card ∧ (copy Dᶜ X g).bag.card < g.bag.card ∧
      ∀ q u, g.at q = some u →
        (copy D X u).bag.card ≤ u.bag.card ∧ (copy Dᶜ X u).bag.card ≤ u.bag.card ∧
        ((copy D X u).bag.card = u.bag.card → (copy Dᶜ X u).bag.card < g.bag.card) ∧
        ((copy Dᶜ X u).bag.card = u.bag.card → (copy D X u).bag.card < g.bag.card) := by
  obtain ⟨C,A,B,D,X,m,common,a,b,_,bigA,bigB,gap⟩ := minimum_of_not_openLinked bad
  obtain ⟨link,names,cover⟩ := joined_spec m.2.1.1 sym links all edges
  have ord : X.card < g.bag.card := by
    have := card_sdiff_add_card_eq_card m.1
    omega
  have root := m.root common a b bigA bigB (H := additions X g)
    (disjoint_left.mpr fun _ h => (mem_sdiff.mp (mem_inter.mp h).2).2) inter_subset_left
  refine ⟨D,X,link,names,cover,ord,?_,?_,?_⟩
  · rw [copy_size]; exact root.1
  · rw [copy_size, ← Finset.sdiff_eq_inter_compl]; exact root.2
  intro q u pos
  have inside : g.Inside G g.bag :=
    fun x hx y e => edges x (mem_sdiff.mp hx).1 y (by rw [all]; exact mem_univ _) e
  obtain ⟨guard,off⟩ := below_root links inside (W := g.bag) inter_subset_left pos
  have h := m.bounds (H := additions X u) sym guard
    (off.mono_left (a.trans sdiff_subset)) (off.mono_left (b.trans sdiff_subset))
    (subset_refl _) (off.symm.mono inter_subset_right common)
    (disjoint_left.mpr fun _ e => (mem_sdiff.mp (mem_inter.mp e).2).2) gap
  rw [copy_size, copy_size, ← Finset.sdiff_eq_inter_compl, bag_parts u.bag D X]
  exact h.sizes

end HasseJump.Frontier.Detour.Select.Fatness
