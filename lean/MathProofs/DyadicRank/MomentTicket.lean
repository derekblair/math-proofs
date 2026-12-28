import MathProofs.DyadicRank.MomentRediscoverRank

/-! At a middle vertex, pair each incident endpoint with labels
from the opposite direction. For the middle vertex itself only
pairs of labels are needed. Equal records collapse across all
middle vertices before the formulas are formed. -/
noncomputable section
namespace DyadicRank.MomentTicket
open Finset
open MomentTwin (Plan Pair)
open Route (Input)
open Sieve.Pinned (sources)
variable {n : ℕ}

abbrev Ticket (n : ℕ) := Pair n × Fin n

def incoming (P : Plan n) (N : Input n) (a : Fin n) :=
  (sources N a).image P.left

def outgoing (P : Plan n) (N : Input n) (a : Fin n) :=
  (N a).toFinset.image P.right

def batch (P : Plan n) (N : Input n) (a : Fin n) : Finset (Ticket n) :=
  let L := incoming P N a
  let R := outgoing P N a
  ((L ×ˢ R).image fun t => (t,a)) ∪
    ((sources N a ×ˢ R).image fun z => ((P.left z.1,z.2),z.1)) ∪
    ((L ×ˢ (N a).toFinset).image fun z => ((z.1,P.right z.2),z.2))

def tickets (P : Plan n) (N : Input n) := univ.biUnion (batch P N)

def jobs (P : Plan n) (N : Input n) := (tickets P N).image Prod.fst

def support (P : Plan n) (N : Input n) (t : Pair n) :=
  ((tickets P N).filter fun z => z.1 = t).image Prod.snd

def volume (P : Plan n) (N : Input n) :=
  ∑ t ∈ jobs P N, ((support P N t).card+1)

/-- Count the three Cartesian products before coalescing repeated records. -/
def issues (P : Plan n) (N : Input n) :=
  ∑ a, ((incoming P N a).card*(outgoing P N a).card +
    (sources N a).card*(outgoing P N a).card + (N a).toFinset.card*(incoming P N a).card)

def Cap (P : Plan n) (N : Input n) (r : ℕ) :=
  ∀ a, (incoming P N a).card ≤ r ∧ (outgoing P N a).card ≤ r

theorem witness (P : Plan n) (N : Input n) {x y a : Fin n} (hx : a ∈ N x) (hy : y ∈ N a) :
    P.key x y ∈ jobs P N ∧ x ∈ support P N (P.key x y) ∧
      y ∈ support P N (P.key x y) ∧ a ∈ support P N (P.key x y) := by
  have hi : x ∈ sources N a := mem_filter.mpr ⟨mem_univ _,hx⟩
  have ho : y ∈ (N a).toFinset := List.mem_toFinset.mpr hy
  have hl : P.left x ∈ incoming P N a := mem_image_of_mem _ hi
  have hr : P.right y ∈ outgoing P N a := mem_image_of_mem _ ho
  let t := P.key x y
  have hm : (t,a) ∈ tickets P N := mem_biUnion.mpr ⟨a,mem_univ _,
    mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨t,mem_product.mpr ⟨hl,hr⟩,rfl⟩))⟩
  have hs (v : Fin n) (h : (t,v) ∈ tickets P N) : v ∈ support P N t :=
    mem_image.mpr ⟨(t,v),mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  refine ⟨mem_image.mpr ⟨(t,a),hm,rfl⟩,hs x ?_,hs y ?_,hs a hm⟩
  · exact mem_biUnion.mpr ⟨a,mem_univ _,mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨(x,P.right y),mem_product.mpr ⟨hi,hr⟩,rfl⟩))⟩
  · exact mem_biUnion.mpr ⟨a,mem_univ _,mem_union_right _
      (mem_image.mpr ⟨(P.left x,y),mem_product.mpr ⟨hl,ho⟩,rfl⟩)⟩

end DyadicRank.MomentTicket
