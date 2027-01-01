import MathProofs.Erdos151.RamseyHigh98

/-! A six that survives a root deletion at full degree is distant from the
root. For each possible retained six, count the roots using its nonneighbors
among the three sixes. This leaves twelve roots of cut maximum degree five
or less, without using price certificates. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Join97
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}

def lowRoots (G : SimpleGraph V) (S : Finset V) :=
  (roots38 G S).filter fun x => ∀ y ∈ dual G S x, (neighborsIn G (dual G S x) y).card ≤ 5

private theorem distant_roots (h : Thin G S 7) (n : S.card = 25) (budget : mass G S ≤ 128)
    (min : ∀ x ∈ S, 5 ≤ (neighborsIn G S x).card) (y : V) (j : y ∈ highs G S) :
    (roots38 G S ∩ distant G S y).card ≤ (dual G (highs G S) y).card := by
  let H := highs G S
  let D := distant G S y
  let F := fun a => neighborsIn G S a ∩ D
  obtain ⟨k,d⟩ := mem_filter.mp j
  have small := h.distant_cap (j := 1) k d (by decide)
  have one (a : V) (i : a ∈ dual G H y) : (F a).card ≤ 1 :=
    small.cap _ inter_subset_right
      ((neighbors_independent h.tf (mem_filter.mp (mem_dual.mp i).1).1).subset inter_subset_left)
  have cover : roots38 G S ∩ D ⊆ (dual G H y).biUnion F := by
    intro x p
    obtain ⟨r,l⟩ := mem_inter.mp p
    obtain ⟨i,dx,e⟩ := mem_filter.mp r
    have := h.mass_split i
    have := (many38 h n budget).1
    have line := high_sum h n budget min x
    rw [dx] at line
    obtain ⟨a,u⟩ := card_pos.mp (show 0 < (neighborsIn G (highs G S) x).card by omega)
    obtain ⟨v,xa⟩ := mem_neighbors.mp u
    have av := (mem_filter.mp v).1
    obtain ⟨away,z⟩ := mem_filter.mp l
    have ne : a ≠ y := by rintro rfl; exact (mem_dual.mp away).2.2 xa.symm
    have no : ¬ G.Adj y a := by
      intro ya
      have hit : a ∈ label G S y x := mem_label.mpr ⟨av,ya,xa⟩
      exact (notMem_empty a) (card_eq_zero.mp z ▸ hit)
    exact mem_biUnion.mpr ⟨a,mem_dual.mpr ⟨v,ne,no⟩,
      mem_inter.mpr ⟨mem_neighbors.mpr ⟨i,xa.symm⟩,l⟩⟩
  exact (card_le_card cover).trans ((card_biUnion_le_card_mul _ F 1 one).trans (by rw [mul_one]))

theorem twelve (h : Thin G S 7) (n : S.card = 25) (budget : mass G S ≤ 128)
    (min : ∀ x ∈ S, 5 ≤ (neighborsIn G S x).card) :
    12 ≤ (lowRoots G S).card := by
  let H := highs G S
  let D := fun y => roots38 G S ∩ distant G S y
  have cover : roots38 G S ⊆ lowRoots G S ∪ H.biUnion D := by
    intro x i
    by_cases ok : ∀ y ∈ dual G S x, (neighborsIn G (dual G S x) y).card ≤ 5
    · exact mem_union_left _ (mem_filter.mpr ⟨i,ok⟩)
    push Not at ok
    obtain ⟨y,j,large⟩ := ok
    obtain ⟨k,ne,no⟩ := mem_dual.mp j
    have := degree_bound h n budget min k
    have eq := degree_split j
    rw [label_symm] at eq
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨k,by omega⟩,
      mem_inter.mpr ⟨i,mem_filter.mpr ⟨mem_dual.mpr
        ⟨(mem_filter.mp i).1,ne.symm,fun e => no e.symm⟩,by omega⟩⟩⟩)
  have size : H.card = 3 := (degrees h n budget min).1
  have line (y : V) (j : y ∈ H) : (D y).card + (neighborsIn G H y).card ≤ 2 := by
    have ub : (D y).card ≤ (dual G H y).card := distant_roots h n budget min y j
    have := dual_size (G := G) j
    omega
  have total := sum_le_sum line
  rw [sum_add_distrib,← mass,sum_const,smul_eq_mul,size] at total
  have ub : (H.biUnion D).card ≤ ∑ y ∈ H, (D y).card := card_biUnion_le
  have count : (roots38 G S).card + mass G H = 18 := count38 h n budget min
  have := (card_le_card cover).trans (card_union_le _ _)
  omega

def smallTable (g : List ℕ) : Bool :=
  (List.range g.length).all fun j => decide ((adj g j).card ≤ 5)

def five : Family :=
  [mask19_38_0,mask19_38_4,mask19_38_5,mask19_38_7,mask19_38_10]

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem small_nine : ∀ g ∈ nine, smallTable g = true → g ∈ five :=
  by decide +kernel

/-- Only prices on tables of maximum degree at most five are required. -/
def lowPrices : Prop :=
  ∀ g ∈ family19_38, smallTable g = true → g ∉ exceptions →
    ∃ ps c b, Weight97.validPrices g ps = true ∧ Weight97.lower g ps c b = true ∧
      c*21 + Weight97.allowance 6 ps < 5*b

theorem low_of_priced (p : priced19) : lowPrices := fun g i _ => p g i

theorem low_layout (test : lowPrices) (h : Thin G S 7) (n : S.card = 25)
    (budget : mass G S ≤ 128) (min : ∀ x ∈ S, 5 ≤ (neighborsIn G S x).card)
    {v : V} (root : v ∈ lowRoots G S) :
    ∃ g ∈ five, ∃ f, Layout G (dual G S v) g f := by
  obtain ⟨u,small⟩ := mem_filter.mp root
  obtain ⟨i,d,cut⟩ := mem_filter.mp u
  have := dual_size (G := G) i
  obtain ⟨g,m,f,r⟩ := covered19_38 (h.away i) (by omega) cut
  have ok : smallTable g = true := by
    apply List.all_eq_true.mpr
    intro j l
    have a := List.mem_range.mp l
    apply decide_eq_true
    rw [← degree r a]
    exact small _ (r.point _ a)
  have left : g ∈ exceptions := by
    by_contra out
    obtain ⟨_,_,_,valid,cost,sep⟩ := test g m ok out
    obtain ⟨xs,mem⟩ := budget_survivor h i r d (t := 21) (by omega) false
    rw [Weight97.empty valid cost sep] at mem
    exact List.not_mem_nil mem
  obtain ⟨z,two,good|bad⟩ := shape g left
  · exact ⟨g,small_nine g good.1 ok,f,r⟩
  obtain ⟨l,e⟩ := mem_filter.mp bad.1
  have a := mem_range.mp l
  have b := (degree r a).trans bad.2
  have := shared h min d (r.point 0 z) (r.point 1 a) ((r.edge 0 z 1 a).mp e)
    ((degree r z).trans two) (by omega)
  omega

theorem floor_of_five (test : lowPrices) (last : Blocked five 6 5 21)
    (h : Thin G S 7) (n : S.card = 25) (min : ∀ x ∈ S, 5 ≤ (neighborsIn G S x).card) :
    130 ≤ mass G S := by
  by_contra! small
  obtain ⟨_,even⟩ := mass_even G S
  have budget : mass G S ≤ 128 := by omega
  have := twelve h n budget min
  obtain ⟨v,root⟩ := card_pos.mp (show 0 < (lowRoots G S).card by omega)
  obtain ⟨g,u,f,r⟩ := low_layout test h n budget min root
  obtain ⟨i,d,cut⟩ := mem_filter.mp (mem_filter.mp root).1
  obtain ⟨grow,empty⟩ := last g u
  obtain ⟨xs,mem⟩ := budget_survivor h i r d (t := 21) (by omega) grow
  rw [empty] at mem
  exact List.not_mem_nil mem

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Join97
