import MathProofs.HasseJump.BagLeafWeaveDirect

/-! # All the selected local derivations survive in the one returned tree -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {P : Area n}
  {price : Prices n} {pools : Pools n} {o : Offer n} {d g h : GuideTree n}

/-- The same final tree contains, up to enlargement, every bag at every
leaf and every local first derivation along a consistent choice of offers. -/
inductive Origin (G : Fin n → Fin n → Bool) (k : ℕ) (price : Prices n) (pools : Pools n)
    (z : GuideTree n) : GuideTree n → Area n → Offer n → Prop where
  | tip {U P : Area n} {o : Offer n} {a : GuideTree n} :
      o ∈ records G k price pools (.tip U) P → Whole G U k a →
      Realizes U (P ∩ U) k o.1 a → a.bag = o.2 → Keeps a z →
      Origin G k price pools z (.tip U) P o
  | fork {U P : Area n} {l r : GuideTree n} {x y : Offer n} {v : Cell n} :
      Origin G k price pools z l U x → Origin G k price pools z r U y →
      (let c := site G k price P U l r
       v ∈ roots c (pools c x.1 y.1) x.1 y.1 ∧
       Keeps (localTree ((scan c (pools c x.1 y.1)).read v)) z) →
      Origin G k price pools z (.fork U l r) P (v.out.target,(x.2 ∪ v.bag) ∪ y.2)

theorem Origin.widen (p : Origin G k price pools g d P o) (m : Keeps g h) :
    Origin G k price pools h d P o := by
  induction p with
  | tip hit w r e b => exact .tip hit w r e (b.trans m)
  | fork _ _ j il ir => exact .fork il ir ⟨j.1,j.2.trans m⟩

theorem read_origin (sym : ∀ i j, G i j = G j i) (link : d.Linked)
    (lift : P ∩ d.names ⊆ d.bag) (inside : d.Inside G P)
    (hit : o ∈ records G k price pools d P) :
    Origin G k price pools (read G k price pools sym d P o link lift inside hit).1 d P o := by
  induction d generalizing P o with
  | tip U =>
    let z := readTip sym hit
    exact .tip hit z.2.1 z.2.2.1 z.2.2.2 (.refl z.1)
  | fork U l r il ir =>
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
    have left := (il link.1 link.2.2.1 el p.2.1).widen z.2.2.first
    have right := (ir link.2.1 link.2.2.2.1 er p.2.2.1).widen z.2.2.second
    have src : Origin G k price pools z.1 (.fork U l r) P
        (cell.1.out.target,(p.1.1.2 ∪ cell.1.bag) ∪ p.1.2.2) :=
      .fork left right ⟨cell.2.1,z.2.2.localKeep⟩
    rw [cell.2.2] at src
    exact src

theorem solve_origin (sym : ∀ i j, G i j = G j i) (link : d.Linked)
    (all : d.names = univ) (edges : d.Covers G)
    (out : solveGuide G k price pools d sym link all edges = some g) :
    ∃ o ∈ records G k price pools d ∅, Origin G k price pools g d ∅ o := by
  unfold solveGuide at out
  split at out
  · rename_i live
    have closed : d.Inside G ∅ := fun x hx y e =>
      edges x (mem_sdiff.mp hx).1 y (by rw [all]; exact mem_univ _) e
    have eq := Option.some.inj out
    rw [← eq]
    exact ⟨_,(chooseRecord _ live).2,read_origin sym link (by simp) closed (chooseRecord _ live).2⟩
  contradiction

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
