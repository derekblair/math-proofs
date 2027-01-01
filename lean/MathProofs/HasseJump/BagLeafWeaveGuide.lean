import MathProofs.HasseJump.BagLeafWeaveRead
import MathProofs.HasseJump.BagLeafComposeGuide

/-! # Soundness of the binary guide scan without a root containment test -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n k : ℕ} {L R P : Area n} {c : Config n} {v : Cell n}
  {g h z d : GuideTree n} {pool : List (Cell n)} {s t : Target n}
  {G : Fin n → Fin n → Bool}

theorem preserve {a : GuideTree n} (m : Keeps a z) (whole : a.Covers G)
    (names : a.names = L) {i j : Fin n} (x : i ∈ L) (y : j ∈ L) (e : G i j = true) :
    ∃ W ∈ z.bags, i ∈ W ∧ j ∈ W := by
  obtain ⟨W,h,b,f⟩ := whole i (names.symm ▸ x) j (names.symm ▸ y) e
  obtain ⟨_,l,u⟩ := m W h
  exact ⟨_,l,u b,u f⟩

def fork (world : World c k L R) (hit : v ∈ roots c pool s t)
    (cut : Split c.graph L c.localBag) (all : Split c.graph (L ∪ c.localBag) R)
    (p : Realizes L c.first k s g) (q : Realizes R c.second k t h)
    (x : Whole c.graph L k g) (y : Whole c.graph R k h) :
    {u // Whole c.graph ((L ∪ c.localBag) ∪ R) k u ∧
      Joint c k L R v v.out.target (localTree ((scan c pool).read v)) g h u} := by
  obtain ⟨u,j⟩ := together world hit p q x y
  have names := (scan_bound world.sym hit).2.1
  have cover := (scan_bound world.sym hit).2.2.1
  have eq : u.names = (L ∪ c.localBag) ∪ R := by
    rw [j.names,x.names,y.names,(mem_filter.mp hit).2.1]
  refine ⟨u,⟨j.linked,eq,?_,small j.realizes⟩,j⟩
  intro a ha b hb e
  rw [eq] at ha hb
  rcases all a ha b hb e with ⟨i,m⟩ | ⟨i,m⟩
  · rcases cut a i b m e with ⟨l,r⟩ | ⟨l,r⟩
    · exact preserve j.first x.cover x.names l r e
    exact preserve j.localKeep cover names l r e
  exact preserve j.second y.cover y.names i m e

def pass (pools : Pools n) (c : Config n) (x y : Offer n) :=
  (roots c (pools c x.1 y.1) x.1 y.1).image fun v =>
    (v.out.target,(x.2 ∪ v.bag) ∪ y.2)

def records (G : Fin n → Fin n → Bool) (k : ℕ) (price : Prices n) (pools : Pools n) :
    GuideTree n → Area n → Finset (Offer n)
  | .tip U, P => guideRecords G k price pools (.tip U) P
  | .fork U l r, P =>
    let a := records G k price pools l U
    let b := records G k price pools r U
    a.biUnion fun x => b.biUnion fun y => pass pools (site G k price P U l r) x y

variable {price : Prices n} {pools : Pools n} {o : Offer n}

theorem contains_old (d : GuideTree n) (P : Area n) :
    guideRecords G k price pools d P ⊆ records G k price pools d P := by
  induction d generalizing P with
  | tip => exact subset_rfl
  | fork U l r il ir =>
    intro z m
    rw [guideRecords] at m
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp m
    obtain ⟨b,hb,j⟩ := mem_biUnion.mp h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp j
    rw [records]
    exact mem_biUnion.mpr ⟨_,il U ha,mem_biUnion.mpr ⟨_,ir U hb,
      mem_image.mpr ⟨v,(mem_filter.mp hv).1,rfl⟩⟩⟩

theorem sound (sym : ∀ i j, G i j = G j i) (link : d.Linked)
    (lift : P ∩ d.names ⊆ d.bag) (inside : d.Inside G P)
    (hit : o ∈ records G k price pools d P) :
    ∃ g, Whole G d.names k g ∧ Realizes d.names (P ∩ d.bag) k o.1 g ∧ g.bag = o.2 := by
  induction d generalizing P o with
  | tip U => exact guide_sound sym link lift inside hit
  | fork U l r il ir =>
    obtain ⟨ll,lr,ul,ur,both⟩ := link
    have el : l.Inside G U := inside.child (r := r) rfl rfl lift both
    have er : r.Inside G U := inside.child (r := l)
      (by rw [GuideTree.names,union_comm l.names])
      (by rw [GuideTree.bags,union_comm l.bags]) lift (by rw [inter_comm]; exact both)
    rw [records] at hit
    obtain ⟨a,ma,j⟩ := mem_biUnion.mp hit
    obtain ⟨b,mb,res⟩ := mem_biUnion.mp j
    obtain ⟨v,m,rfl⟩ := mem_image.mp res
    obtain ⟨g,x,p,ga⟩ := il ll ul el ma
    obtain ⟨h,y,q,hb⟩ := ir lr ur er mb
    have world : World (site G k price P U l r) k l.names r.names :=
      ⟨sym,rfl,by rw [inter_comm]; exact subset_inter inter_subset_left ul,
        by rw [inter_comm]; exact subset_inter inter_subset_left ur,both,inter_subset_right⟩
    obtain ⟨z,ok,u⟩ := fork world m (side_cut sym el subset_rfl)
      (side_cut_flip sym er subset_union_right) p q x y
    have names : (GuideTree.fork U l r).names = (l.names ∪ U) ∪ r.names := by
      rw [GuideTree.names]
      ac_rfl
    rw [names]
    exact ⟨z,ok,u.realizes,by rw [u.root,combined,ga,hb]⟩

theorem width (sym : ∀ i j, G i j = G j i) (link : d.Linked)
    (all : d.names = univ) (edges : d.Covers G)
    (hit : (records G k price pools d ∅).Nonempty) :
    TreewidthLE (fun x y => G x y = true) k := by
  obtain ⟨o,m⟩ := hit
  have inside : d.Inside G ∅ := fun x hx y e =>
    edges x (mem_sdiff.mp hx).1 y (by rw [all]; exact mem_univ _) e
  obtain ⟨g,h,_⟩ := sound sym link (by simp) inside m
  obtain ⟨T,_⟩ := GuideTree.decomposition (R := fun x y => G x y = true)
    (fun _ _ e => e) h.linked (h.names.trans all) h.cover h.small
  exact ⟨T⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
