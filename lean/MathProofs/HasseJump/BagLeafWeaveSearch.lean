import MathProofs.HasseJump.BagLeafWeaveDirect
import MathProofs.HasseJump.BagLeafWeavePlay
import MathProofs.HasseJump.BagLeafPriceFlow

/-! # The compact guide reader accepts exactly the finite compatible certificates -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {P : Area n} {price : Prices n}
  {d : GuideTree n} {o : Offer n} {pools : Pools n}

/-- At leaves require an actual realization of a clean, short labelling.
At forks give just a finite tree of local tests with the indicated ports.
No price oracle, directory or search depth is part of a witness. -/
inductive Certificate (G : Fin n → Fin n → Bool) (k : ℕ) (rate : Prices n) :
    GuideTree n → Area n → Offer n → Prop where
  | tip {U P : Area n} {q : Shape n} {s : Target n} {g : GuideTree n} : q ≠ Shape.pad → q.names = P ∩ U → q.clean = true → Labels k true q s →
      Realizes U (P ∩ U) k s g → g.Linked → g.names = U → g.Covers G →
      Certificate G k rate (.tip U) P (s,g.bag)
  | fork {U P : Area n} {l r : GuideTree n} {x y : Offer n} {v : Cell n} : Certificate G k rate l U x → Certificate G k rate r U y →
      Plays (site G k rate P U l r) v → v.seen = U → v.fst = some x.1 → v.snd = some y.1 →
      Certificate G k rate (.fork U l r) P (v.out.target,(x.2 ∪ v.bag) ∪ y.2)

theorem certificate (sym : ∀ i j, G i j = G j i) (m : o ∈ records G k price pools d P) :
    Certificate G k price d P o := by
  induction d generalizing P o with
  | tip U =>
    rw [records,guideRecords] at m
    obtain ⟨⟨q,s⟩,p,a⟩ := mem_biUnion.mp m
    obtain ⟨B,b,rfl⟩ := mem_image.mp a
    obtain ⟨ne,eq,ok,lab,_⟩ := catalogue_sound sym p
    obtain ⟨g,h,l,u,c,rfl⟩ := (Leaf.mem_roots sym).mp b
    exact .tip ne eq ok lab h l u c
  | fork U l r il ir =>
    rw [records] at m
    obtain ⟨x,h,a⟩ := mem_biUnion.mp m
    obtain ⟨y,j,b⟩ := mem_biUnion.mp a
    obtain ⟨v,f,rfl⟩ := mem_image.mp b
    obtain ⟨key,seen,one,two⟩ := mem_filter.mp f
    exact .fork (il h) (ir j) (plays_of_hit key) seen one two

theorem Certificate.accept (sym : ∀ i j, G i j = G j i) (h : Certificate G k price d P o) :
    o ∈ records G k price Edit.compact d P := by
  induction h with
  | @tip U P q s g ne eq ok lab f l a c =>
    have b := (Leaf.mem_roots sym).mpr ⟨g,f,l,a,c,rfl⟩
    have pass : passes G U (P ∩ U) k s = true := by
      rw [passes,decide_eq_true_eq]
      exact nonempty_iff_ne_empty.mp ⟨_,b⟩
    have z : (q,s) ∈ catalogue G U (P ∩ U) k := mem_catalogue.mpr
      ⟨Shape.mem_shapes.mpr ⟨ne,eq,ok⟩,mem_filter.mpr ⟨mem_proposals.mpr lab,pass⟩⟩
    rw [records,guideRecords]
    exact mem_biUnion.mpr ⟨(q,s),z,mem_image.mpr ⟨_,b,rfl⟩⟩
  | fork _ _ p seen one two il ir =>
    rw [records]
    exact mem_biUnion.mpr ⟨_,il,mem_biUnion.mpr ⟨_,ir,mem_image.mpr
      ⟨_,compact_iff.mpr ⟨p,seen,one,two⟩,rfl⟩⟩⟩

theorem maximal (sym : ∀ i j, G i j = G j i) (d : GuideTree n) (P : Area n) :
    records G k price pools d P ⊆ records G k price Edit.compact d P :=
  fun _ m => (certificate sym m).accept sym

def search (G : Fin n → Fin n → Bool) (k : ℕ) (d : GuideTree n)
    (sym : ∀ i j, G i j = G j i) (link : d.Linked) (all : d.names = univ) (edges : d.Covers G) :=
  solveGuide G k (Price.price G) Edit.compact d sym link all edges

theorem search_spec (k : ℕ) (sym : ∀ i j, G i j = G j i)
    (link : d.Linked) (all : d.names = univ) (edges : d.Covers G) :
    let ans := search G k d sym link all edges
    (ans.isSome = true ↔ ∃ o, Certificate G k (Price.price G) d ∅ o) ∧
      ∀ z, ans = some z → Whole G univ k z := by
  have s := solveGuide_spec (k := k) (price := Price.price G) (pools := Edit.compact)
    sym link all edges
  refine ⟨s.1.trans ?_,s.2⟩
  exact ⟨fun ⟨o,m⟩ => ⟨o,certificate sym m⟩,fun ⟨o,h⟩ => ⟨o,h.accept sym⟩⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
