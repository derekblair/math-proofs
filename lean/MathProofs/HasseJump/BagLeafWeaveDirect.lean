import MathProofs.HasseJump.BagLeafWeavePick
import MathProofs.HasseJump.BagLeafSmallWitness

/-! # Direct reconstruction down the guide, with a leaf query only at tips -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {P U : Area n}
  {price : Prices n} {pools : Pools n} {o : Offer n} {d g : GuideTree n}

abbrev Answer (G : Fin n → Fin n → Bool) (k : ℕ) (d : GuideTree n) (P : Area n) (o : Offer n) :=
  {g // Whole G d.names k g ∧ Realizes d.names (P ∩ d.bag) k o.1 g ∧ g.bag = o.2}

def getFound {α : Type} (p : Option α) (h : ∃ x, p = some x) : {x // p = some x} :=
  match p with
  | some x => ⟨x,rfl⟩
  | none => False.elim (by simp at h)

def readTip (sym : ∀ i j, G i j = G j i)
    (hit : o ∈ records G k price pools (.tip U) P) : Answer G k (.tip U) P o := by
  have m : o.2 ∈ Leaf.roots G U (P ∩ U) k o.1 := by
    rw [records,guideRecords] at hit
    obtain ⟨_,_,a⟩ := mem_biUnion.mp hit
    obtain ⟨_,f,rfl⟩ := mem_image.mp a
    exact f
  have ex : ∃ p, Direction.smallAt G U (P ∩ U) k o.1 o.2 U = some p := by
    rw [Direction.smallAt_complete sym,Direction.directional_eq sym]
    exact m
  let p := getFound _ ex
  refine ⟨p.1.tree,?_⟩
  obtain ⟨⟨e,f,_,j,l,r,h,sm⟩,b⟩ := Direction.smallAt_result sym p.2
  exact ⟨⟨l,r,h,sm⟩,⟨_,e,fixed_iff.mpr ⟨_,f,j⟩⟩,b⟩

def read (G : Fin n → Fin n → Bool) (k : ℕ) (price : Prices n) (pools : Pools n)
    (sym : ∀ i j, G i j = G j i) :
    (d : GuideTree n) → (P : Area n) → (o : Offer n) → d.Linked →
    P ∩ d.names ⊆ d.bag → d.Inside G P → o ∈ records G k price pools d P → Answer G k d P o
  | .tip _, _, _, _, _, _, hit => readTip sym hit
  | .fork U l r, P, o, link, lift, inside, hit => by
    have el : l.Inside G U := inside.child (r := r) rfl rfl lift link.2.2.2.2
    have er : r.Inside G U := inside.child (r := l)
      (by rw [GuideTree.names,union_comm l.names])
      (by rw [GuideTree.bags,union_comm l.bags]) lift (by rw [inter_comm]; exact link.2.2.2.2)
    let c := site G k price P U l r
    let p := childRecords o pools c (records G k price pools l U) (records G k price pools r U) hit
    let a := read G k price pools sym l U p.1.1 link.1 link.2.2.1 el p.2.1
    let b := read G k price pools sym r U p.1.2 link.2.1 link.2.2.2.1 er p.2.2.1
    let cell := chooseCell o p.1.1 p.1.2 pools c p.2.2.2
    have world : World c k l.names r.names :=
      ⟨sym,rfl,by rw [inter_comm]; exact subset_inter inter_subset_left link.2.2.1,
        by rw [inter_comm]; exact subset_inter inter_subset_left link.2.2.2.1,
        link.2.2.2.2,inter_subset_right⟩
    let z := fork world cell.2.1 (side_cut sym el subset_rfl) (side_cut_flip sym er subset_union_right)
      a.2.2.1 b.2.2.1 a.2.1 b.2.1
    refine ⟨z.1,?_⟩
    have names : (GuideTree.fork U l r).names = (l.names ∪ U) ∪ r.names := by
      rw [GuideTree.names]
      ac_rfl
    have e := cell.2.2
    have root : z.1.bag = o.2 := by
      rw [z.2.2.root,combined,a.2.2.2,b.2.2.2]
      exact congrArg Prod.snd e
    rw [names,← show cell.1.out.target = o.1 from congrArg Prod.fst e]
    exact ⟨z.2.1,z.2.2.realizes,root⟩

def solveGuide (G : Fin n → Fin n → Bool) (k : ℕ) (price : Prices n) (pools : Pools n)
    (d : GuideTree n) (sym : ∀ i j, G i j = G j i) (link : d.Linked)
    (all : d.names = univ) (edges : d.Covers G) : Option (GuideTree n) :=
  if h : (records G k price pools d ∅).Nonempty then
    let o := chooseRecord _ h
    have closed : d.Inside G ∅ := fun x hx y e =>
      edges x (mem_sdiff.mp hx).1 y (by rw [all]; exact mem_univ _) e
    some (read G k price pools sym d ∅ o.1 link (by simp) closed o.2).1
  else none

theorem solveGuide_spec (sym : ∀ i j, G i j = G j i) (link : d.Linked)
    (all : d.names = univ) (edges : d.Covers G) :
    let ans := solveGuide G k price pools d sym link all edges
    (ans.isSome = true ↔ (records G k price pools d ∅).Nonempty) ∧
      ∀ z, ans = some z → Whole G univ k z := by
  unfold solveGuide
  split
  · rename_i h
    have closed : d.Inside G ∅ := fun x hx y e =>
      edges x (mem_sdiff.mp hx).1 y (by rw [all]; exact mem_univ _) e
    let o := chooseRecord _ h
    let z := read G k price pools sym d ∅ o.1 link (by simp) closed o.2
    refine ⟨iff_of_true rfl h,?_⟩
    intro t e
    have eq : z.1 = t := Option.some.inj e
    rw [← eq,← all]
    exact z.2.1
  rename_i miss
  simp [miss]

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
