import MathProofs.HasseJump.BagLeafWeaveRegions
import MathProofs.HasseJump.BagLeafWeaveRoute

/-! # Returning an attachment or an extra copy from either input -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n k i : ℕ} {U A B L R D : Area n} {c : Config n} {v : Cell n}
  {s : Target n} {g h t z x y : GuideTree n}

structure Joint (c : Config n) (k : ℕ) (L R : Area n) (v : Cell n)
    (s : Target n) (t g h z : GuideTree n) : Prop where
  root : z.bag = combined v g h
  names : z.names = (g.names ∪ v.seen) ∪ h.names
  linked : z.Linked
  realizes : Realizes ((L ∪ c.localBag) ∪ R) c.outgoing k s z
  localKeep : Keeps t z
  first : Keeps g z
  second : Keeps h z

abbrev Merged (c : Config n) (k : ℕ) (L R : Area n) (v : Cell n)
    (s : Target n) (t g h : GuideTree n) :=
  {z // Joint c k L R v s t g h z}

theorem Joint.zone (j : Joint c k L R v s t g h z) (w : World c k L R)
    (f : Frame c L R v g h) : Zone c.localBag L R v.seen g.names h.names z.names :=
  ⟨j.names,f.seen,f.left.sub,f.right.sub,f.left.seen,f.right.seen,w.apart⟩

theorem Joint.rootZone (j : Joint c k L R v s t g h z) (w : World c k L R)
    (f : Frame c L R v g h) : Zone c.localBag L R v.bag g.bag h.bag z.bag := by
  rw [j.root]
  exact f.root w

def Joint.raise {u : Target n} (j : Joint c k L R v s t g h z) (e : Raises s u) :
    Merged c k L R v u t g h := by
  have p := fit_realizes e j.realizes j.linked
  have q := fit_lift ((L ∪ c.localBag) ∪ R) c.outgoing k u j.linked
  exact ⟨_,q.root.trans j.root,q.names.trans j.names,q.linked,p,j.localKeep.trans q.keeps,
    j.first.trans q.keeps,j.second.trans q.keeps⟩

theorem Socket.covers (m : Socket B x y z) (d : D ⊆ B) (a : Keeps g x) (b : Keeps h y) :
    Keeps (.fork D g h) z := by
  intro W hw
  rcases mem_insert.mp hw with rfl|u
  · have hit : z.bag ∈ z.bags := by cases z <;> simp [GuideTree.bag,GuideTree.bags]
    exact ⟨_,hit,d.trans m.bag.ge⟩
  exact (mem_union.mp u).elim ((a.trans m.left) W) ((b.trans m.right) W)

def attach (link : (GuideTree.fork D x y).Linked)
    (p : Realizes U A k s z) (lz : z.Linked)
    (choice : B ∈ choices U A k s.mask (load (some s)))
    (sub : D ⊆ B) (up : B ∩ z.names ⊆ z.bag)
    (root : B ∩ y.names ⊆ D) (cross : z.names ∩ y.names ⊆ D)
    (sm : Small k y) (off : y.names ∩ A ⊆ D) :
    Mounted U A B k s z y :=
  mount_copy choice p ⟨sm,off.trans sub⟩ lz link.2.1
    ⟨up,(subset_inter root inter_subset_right).trans link.2.2.2.1,cross.trans sub⟩

theorem side_off (sub : y.names ⊆ L) (a : L ∩ U ⊆ A) (off : y.names ∩ A ⊆ D)
    (s : B ⊆ U) : B ∩ y.names ⊆ D := by
  rw [inter_comm]
  exact (subset_inter inter_subset_left ((inter_subset_inter sub s).trans a)).trans off

def Joint.extendLeft (j : Joint c k L R v s t x h z) (w : World c k L R)
    (bs : v.bag ⊆ v.seen) (f : Frame c L R v x h) (u : Frame c L R v (.fork D x y) h)
    (link : (GuideTree.fork D x y).Linked)
    (choice : combined v (.fork D x y) h ∈ choices ((L ∪ c.localBag) ∪ R)
      c.outgoing k s.mask (load (some s))) (sm : Small k y) (off : y.names ∩ c.first ⊆ D) :
    Merged c k L R v s t (.fork D x y) h := by
  have sy : y.names ⊆ L := second_sub.trans u.left.sub
  have meet : h.names ∩ y.names ⊆ D := by
    rw [inter_comm]
    intro i m
    obtain ⟨a,b⟩ := mem_inter.mp m
    exact off (mem_inter.mpr ⟨a,w.left (mem_inter.mpr ⟨sy a,
      w.apart (mem_inter.mpr ⟨sy a,f.right.sub b⟩)⟩)⟩)
  have localOff := fun {B} (s : B ⊆ c.localBag) => side_off sy w.left off s
  have up := (u.root w).cross (F := combined v x h) (j.zone w f) (inter_subset_left.trans
    (subset_union_right.trans subset_union_left)) (link.2.2.1.trans
    (subset_union_left.trans subset_union_left)) (inter_subset_left.trans subset_union_right)
  have d : D ⊆ combined v (.fork D x y) h := subset_union_left.trans subset_union_left
  obtain ⟨_,m,a⟩ := attach link j.realizes j.linked choice d (up.trans j.root.ge)
    (by rw [combined,union_inter_distrib_right,union_inter_distrib_right]
        exact union_subset (union_subset inter_subset_left (localOff f.bag))
          ((inter_subset_inter h.bag_subset_names subset_rfl).trans meet))
    (by rw [j.names,union_inter_distrib_right,union_inter_distrib_right]
        exact union_subset (union_subset link.2.2.2.2 (localOff f.seen)) meet)
    sm (by rw [inter_comm]; exact side_off sy w.left off w.out)
  refine ⟨_,m.bag,?_,m.linked,a,j.localKeep.trans m.left,m.covers d j.first (.refl _),
    j.second.trans m.left⟩
  rw [m.names,j.names,combined,GuideTree.bag,GuideTree.names]
  ext e
  have b : e ∈ v.bag → e ∈ v.seen := fun m => bs m
  have q : e ∈ h.bag → e ∈ h.names := fun m => h.bag_subset_names m
  simp only [mem_union]
  tauto

def Joint.extendRight (j : Joint c k L R v s t g x z) (w : World c k L R)
    (bs : v.bag ⊆ v.seen) (f : Frame c L R v g x) (u : Frame c L R v g (.fork D x y))
    (link : (GuideTree.fork D x y).Linked)
    (choice : combined v g (.fork D x y) ∈ choices ((L ∪ c.localBag) ∪ R)
      c.outgoing k s.mask (load (some s))) (sm : Small k y) (off : y.names ∩ c.second ⊆ D) :
    Merged c k L R v s t g (.fork D x y) := by
  have sy : y.names ⊆ R := second_sub.trans u.right.sub
  have meet : g.names ∩ y.names ⊆ D := by
    intro i m
    obtain ⟨a,b⟩ := mem_inter.mp m
    exact off (mem_inter.mpr ⟨b,w.right (mem_inter.mpr ⟨sy b,
      w.apart (mem_inter.mpr ⟨f.left.sub a,sy b⟩)⟩)⟩)
  have localOff := fun {B} (s : B ⊆ c.localBag) => side_off sy w.right off s
  have up := (u.root w).cross (F := combined v g x) (j.zone w f) (inter_subset_left.trans
    (subset_union_right.trans subset_union_left)) (inter_subset_left.trans
    (subset_union_left.trans subset_union_left)) (link.2.2.1.trans subset_union_right)
  have d : D ⊆ combined v g (.fork D x y) := subset_union_right
  obtain ⟨_,m,a⟩ := attach link j.realizes j.linked choice d (up.trans j.root.ge)
    (by rw [combined,union_inter_distrib_right,union_inter_distrib_right]
        exact union_subset (union_subset
          ((inter_subset_inter g.bag_subset_names subset_rfl).trans meet) (localOff f.bag))
          inter_subset_left)
    (by rw [j.names,union_inter_distrib_right,union_inter_distrib_right]
        exact union_subset (union_subset meet (localOff f.seen)) link.2.2.2.2)
    sm (by rw [inter_comm]; exact side_off sy w.right off w.out)
  refine ⟨_,m.bag,?_,m.linked,a,j.localKeep.trans m.left,j.first.trans m.left,
    m.covers d j.second (.refl _)⟩
  rw [m.names,j.names,combined,GuideTree.bag,GuideTree.names]
  ext e
  have b : e ∈ v.bag → e ∈ v.seen := fun m => bs m
  have q : e ∈ g.bag → e ∈ g.names := fun m => g.bag_subset_names m
  simp only [mem_union]
  tauto

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
