import MathProofs.HasseJump.BagLeafWeaveGuide
import MathProofs.HasseJump.BagLeafWeaveOrder

/-! # Recovering both child records and their common local rule -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n : ℕ} {o : Offer n} {pools : Pools n} {c : Config n}
  {X Y : Finset (Offer n)}

def chooseRecord (X : Finset (Offer n)) (m : X.Nonempty) : {a // a ∈ X} := by
  have ne : ordered X ≠ [] := by
    obtain ⟨a,h⟩ := m
    exact List.ne_nil_of_mem (mem_ordered.mpr h)
  exact ⟨_,mem_ordered.mp (List.head_mem ne)⟩

def childRecords (o : Offer n) (pools : Pools n) (c : Config n) (X Y : Finset (Offer n))
    (hit : o ∈ X.biUnion fun x => Y.biUnion fun y => pass pools c x y) :
    {p : Offer n × Offer n // p.1 ∈ X ∧ p.2 ∈ Y ∧ o ∈ pass pools c p.1 p.2} := by
  let S := X.filter fun x => o ∈ Y.biUnion fun y => pass pools c x y
  have live : S.Nonempty := by
    obtain ⟨x,a,b⟩ := mem_biUnion.mp hit
    exact ⟨x,mem_filter.mpr ⟨a,b⟩⟩
  let a := chooseRecord S live
  have x := mem_filter.mp a.2
  let T := Y.filter fun y => o ∈ pass pools c a.1 y
  have yes : T.Nonempty := by
    obtain ⟨y,b,m⟩ := mem_biUnion.mp x.2
    exact ⟨y,mem_filter.mpr ⟨b,m⟩⟩
  let b := chooseRecord T yes
  exact ⟨(a.1,b.1),x.1,mem_filter.mp b.2⟩

def chooseCell (o x y : Offer n) (pools : Pools n) (c : Config n) (hit : o ∈ pass pools c x y) :
    {v // v ∈ roots c (pools c x.1 y.1) x.1 y.1 ∧
      (v.out.target,(x.2 ∪ v.bag) ∪ y.2) = o} := by
  let L := pools c x.1 y.1
  let S := L.filter fun v => decide (v ∈ roots c L x.1 y.1 ∧
    (v.out.target,(x.2 ∪ v.bag) ∪ y.2) = o)
  have ne : S ≠ [] := by
    obtain ⟨v,m,e⟩ := mem_image.mp hit
    have key := (mem_filter.mp m).1
    have sub : v ∈ L.toFinset := Discovery.contained (system c L) _ key
    have hv : v ∈ S := List.mem_filter.mpr ⟨List.mem_toFinset.mp sub,decide_eq_true ⟨m,e⟩⟩
    exact List.ne_nil_of_mem hv
  exact ⟨_,of_decide_eq_true (List.mem_filter.mp (List.head_mem ne)).2⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
