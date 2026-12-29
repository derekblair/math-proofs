import MathProofs.Erdos151.RamseyEight128Cycle
import MathProofs.Erdos151.RamseyEight128Path

/-! With a degree-six triple and at least nine contacts, all but one
of the untouched doubles form an independent set. The remaining
vertex must meet the whole set. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Eight128

variable {A : SimpleGraph Point} {B Z I H : Finset Point} {x u : Point} {k : ℕ}

theorem star (tf : TriangleFreeOn A univ) (size : Z.card = k+2)
    (dense : 2 * (k+1) ≤ mass A Z) (many : B.card * k < links A Z B) :
    mass A Z = 2 * (k+1) ∧
    ∃ u ∈ Z, ∃ I ⊆ Z, I.card = k+1 ∧ (∀ z ∈ I, A.Adj u z) ∧
      links A Z B = (neighborsIn A B u).card + links A I B := by
  obtain ⟨S,sub,num,ind⟩ := fan tf many
  have one : (Z \ S).card = 1 := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨v,single⟩ := card_eq_one.mp one
  have mv : v ∈ Z := (mem_sdiff.mp (show v ∈ Z \ S by rw [single]; simp)).1
  have split := links_join (G := A) (show Disjoint (Z \ S) S from sdiff_disjoint)
  have back := links_add (G := A) (U := B) (show Disjoint (Z \ S) S from sdiff_disjoint)
  have zero : mass A S = 0 := links_independent ind
  have singleZero : mass A {v} = 0 := links_independent (ActiveCuts.one_independent A v)
  rw [sdiff_union_of_subset sub,single,zero,singleZero,links,sum_singleton] at split
  rw [sdiff_union_of_subset sub,single,
    show links A {v} B = (neighborsIn A B v).card by rw [links,sum_singleton]] at back
  have inc : neighborsIn A S v ⊆ S := filter_subset _ _
  have := card_le_card inc
  have full := eq_of_subset_of_card_le inc (by omega)
  exact ⟨by omega,v,mv,S,sub,num,fun _ m => (mem_neighbors.mp (full.symm.subset m)).2,back⟩

private theorem triple_cost (h : Thin A univ 8) (out : x ∉ I)
    (side : ∀ y ∈ H, A.Adj x y) (contact : ∀ z ∈ I, ∀ y ∈ H, A.Adj z y)
    (three : H.card = 3) (num : I.card = 3) :
    6 ≤ ∑ y ∈ H, SixJoined.charge A y := by
  have each (y) (m : y ∈ H) :
      4 + SixJoined.charge A y ≤ ∑ v ∈ H, SixJoined.charge A v := by
    have pay := shared h (H := H.erase y) out
      (fun v j => side v (mem_erase.mp j).2)
      (fun z i v j => contact z i v (mem_erase.mp j).2)
      (by rw [card_erase_of_mem m,three])
    rw [← add_sum_erase _ _ m]
    omega
  have := sum_le_sum each
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,three] at this
  omega

theorem star_cost (h : Thin A univ 8) (out : x ∉ I) (side : ∀ y ∈ B, A.Adj x y)
    (four : B.card = 4) (num : I.card = 3) (contact : ∀ z ∈ I, A.Adj u z)
    (cap : ∀ z ∈ I, (neighborsIn A B z).card ≤ 3)
    (many : 10 ≤ (neighborsIn A B u).card + links A I B) :
    6 ≤ ∑ y ∈ B, SixJoined.charge A y := by
  have total := sum_le_sum cap
  have edge := sum_le_sum (s := I) fun z m => adjacent h.tf (contact z m) B
  rw [sum_const,smul_eq_mul,num] at total
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,num,four] at edge
  unfold links at many
  let H := B \ neighborsIn A B u
  have size : H.card = 3 := by
    unfold H
    rw [card_sdiff_of_subset (show neighborsIn A B u ⊆ B from filter_subset _ _),four]
    omega
  have same (z) (m : z ∈ I) : neighborsIn A B z = H := by
    refine eq_of_subset_of_card_le (side_subset h.tf (contact z m) B) ?_
    by_contra! low
    have bad := sum_lt_sum cap ⟨z,m,by omega⟩
    rw [sum_const,smul_eq_mul,num] at bad
    omega
  have sub : H ⊆ B := sdiff_subset
  refine le_trans ?_ (sum_le_sum_of_subset (f := SixJoined.charge A) sub)
  exact triple_cost h out (fun y m => side y (sub m))
    (fun z j _ m => (mem_neighbors.mp ((same z j).symm.subset m)).2) size num

end Erdos151.MarkSums.Eight128
