import MathProofs.Erdos151.RamseySixJoinedCosts
import MathProofs.Erdos151.RamseyTripleWalks

/-! Six doubles around adjacent triples. Nine edges on the doubles
require at least nine units of degree above five. In the remaining
case exactly four doubles see triples, so count the edges from the
last two doubles using the charges at each end. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixJoined

variable {A : SimpleGraph Point} {D S Z : Finset Point} {x y : Point} {i j : ℕ}

private theorem full (h : Thin A univ 8) (size : D.card = 6) (top : mass A D = 18) :
    9 ≤ ∑ z ∈ D, charge A z := by
  have three (z) (m : z ∈ D) : 3 ≤ (neighborsIn A D z).card := by
    have cap := LowPairs.mass_bound h.tf (D.erase z)
    rw [card_erase_of_mem m,size] at cap
    have := mass_erase A m
    omega
  have square := sum_le_sum (s := D) fun z m =>
    Nat.mul_le_mul_right (neighborsIn A D z).card (three z m)
  have cost := sum_le_sum (s := D) fun z m =>
    Nat.mul_le_mul_right (charge A z) (three z m)
  rw [← mul_sum] at square cost
  have eq : (∑ z ∈ D, (neighborsIn A D z).card) = 18 := top
  rw [eq] at square
  have bound := TripleWalks.edge_moment (T := D) (q := charge A) h D
    (fun z _ => degree A z)
  rw [links_self,top,size] at bound
  omega

private theorem pair_limit (tf : TriangleFreeOn A univ) (pair : Z.card = 2)
    (four : S.card = 4) (hit : 0 < mass A Z) : links A Z S ≤ 4 := by
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp pair
  have e : A.Adj u v := by
    by_contra no
    rw [DoubleSides.nonedge_mass no] at hit
    omega
  have dis : Disjoint (neighborsIn A S u) (neighborsIn A S v) :=
    disjoint_left.mpr fun z a b => tf (mem_univ _) (mem_univ _) (mem_univ z)
      e (mem_neighbors.mp a).2 (mem_neighbors.mp b).2
  have sub : neighborsIn A S u ∪ neighborsIn A S v ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  rw [links,sum_pair ne,← card_union_of_disjoint dis]
  exact (card_le_card sub).trans four.le

private theorem side_limit (tf : TriangleFreeOn A univ) (pair : Z.card = 2)
    (four : S.card = 4) (hit : 0 < mass A S) : links A Z S ≤ 6 := by
  have each (z) (_ : z ∈ Z) : (neighborsIn A S z).card ≤ 3 := by
    by_contra! big
    have eq := eq_of_subset_of_card_le (show neighborsIn A S z ⊆ S from filter_subset _ _)
      (by omega)
    have ind := DoubleSides.side_ind tf S z
    rw [eq] at ind
    exact hit.ne' (links_independent ind)
  have := sum_le_sum each
  rw [sum_const,smul_eq_mul,pair] at this
  exact this

private theorem arithmetic {M E N F P Q : ℕ} (many : 14 ≤ M) (total : M = N+2*E+2*F)
    (cap : 2*N ≤ 2^2) (budget : 3*(P+Q) ≤ 12+M) (pay : 4+2*E ≤ P)
    (left : F ≤ 2*Q) (right : F ≤ 2+P)
    (last : 0 < N → F ≤ 4) (edge : 0 < E → F ≤ 6) : False := by
  by_cases n : 0 < N
  · have := last n
    omega
  by_cases e : 0 < E
  · have := edge e
    omega
  omega

set_option maxHeartbeats 600000 in
private theorem four_sides (h : Thin A univ 8) (size : D.card = 6)
    (low : ∀ z ∈ D, (neighborsIn A univ z).card ≤ 7)
    (out : x ∉ D) (out' : y ∉ D)
    (dx : (neighborsIn A univ x).card ≤ 5) (dy : (neighborsIn A univ y).card ≤ 5)
    (e : A.Adj x y) (slots : (neighborsIn A D x).card + (neighborsIn A D y).card = 4)
    (many : 14 ≤ mass A D) (budget : 3*(∑ z ∈ D, charge A z) ≤ 12+mass A D) : False := by
  let B := neighborsIn A D x
  let C := neighborsIn A D y
  let S := B ∪ C
  let Z := D \ S
  have sub : S ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have rem : Z ⊆ D := sdiff_subset
  have dis : Disjoint B C := disjoint_left.mpr fun z u v =>
    h.tf (mem_univ _) (mem_univ _) (mem_univ z) e (mem_neighbors.mp u).2 (mem_neighbors.mp v).2
  have four : S.card = 4 := (card_union_of_disjoint dis).trans slots
  have pair : Z.card = 2 := by
    have eq : Z.card + S.card = D.card := card_sdiff_add_card_eq_card sub
    omega
  have inside := links_join (G := A) dis
  have emptyB : mass A B = 0 := links_independent (DoubleSides.side_ind h.tf D x)
  have emptyC : mass A C = 0 := links_independent (DoubleSides.side_ind h.tf D y)
  rw [emptyB,emptyC,zero_add,zero_add] at inside
  change mass A S = 2 * links A B C at inside
  have total := links_join (G := A) (show Disjoint Z S from sdiff_disjoint)
  rw [show Z ∪ S = D from sdiff_union_of_subset sub,inside] at total
  have cap := LowPairs.mass_bound h.tf Z
  rw [pair] at cap
  have px : C.card + links A C B ≤ ∑ z ∈ C, charge A z := cross h out out' dx e
  have py : B.card + links A B C ≤ ∑ z ∈ B, charge A z := cross h out' out dy e.symm
  rw [links_flip] at px
  have sum : (∑ z ∈ Z, charge A z) + (∑ z ∈ S, charge A z) = ∑ z ∈ D, charge A z :=
    sum_sdiff sub
  have sep : (∑ z ∈ S, charge A z) = (∑ z ∈ B, charge A z) + ∑ z ∈ C, charge A z :=
    sum_union dis
  have split : links A Z S = links A Z B + links A Z C := links_split dis
  change B.card + C.card = 4 at slots
  refine arithmetic (P := ∑ z ∈ S, charge A z) (Q := ∑ z ∈ Z, charge A z)
    many total cap (by omega) (by omega) ?_ ?_ (pair_limit h.tf pair four) ?_
  · have bx : links A Z B ≤ ∑ z ∈ Z, charge A z := from_pair h out dx rem
    have cy : links A Z C ≤ ∑ z ∈ Z, charge A z := from_pair h out' dy rem
    omega
  · have bx : links A Z B ≤ 1 + ∑ z ∈ B, charge A z :=
      to_pair h low pair rem out dx (Nat.le_trans (Nat.le_add_right _ _) py)
    have cy : links A Z C ≤ 1 + ∑ z ∈ C, charge A z :=
      to_pair h low pair rem out' dy (Nat.le_trans (Nat.le_add_right _ _) px)
    omega
  intro hit
  exact side_limit h.tf pair four (by omega)

theorem joined (h : Thin A univ 8) (size : D.card = 6)
    (low : ∀ z ∈ D, (neighborsIn A univ z).card ≤ 7)
    (out : x ∉ D) (out' : y ∉ D)
    (dx : (neighborsIn A univ x).card ≤ 5+i) (dy : (neighborsIn A univ y).card ≤ 5+j)
    (ix : i ≤ 1) (iy : j ≤ 1) (e : A.Adj x y)
    (slots : (neighborsIn A D x).card + (neighborsIn A D y).card ≤ 4)
    (need : 38+4*(i+j) ≤ 4*((neighborsIn A D x).card+(neighborsIn A D y).card+2)+mass A D)
    (budget : 12+4*(i+j)+3*(∑ z ∈ D, ((neighborsIn A univ z).card - 5)) ≤
      4*((neighborsIn A D x).card+(neighborsIn A D y).card+2)+mass A D) : False := by
  change 12+4*(i+j)+3*(∑ z ∈ D, charge A z) ≤ _ at budget
  have cap := LowPairs.mass_bound h.tf D
  rw [size] at cap
  have forced : i+j = 0 ∧ (neighborsIn A D x).card + (neighborsIn A D y).card = 4 := by
    by_cases top : mass A D = 18
    · have := full h size top
      omega
    omega
  exact four_sides h size low out out' (by omega) (by omega) e forced.2 (by omega) (by omega)

end Erdos151.MarkSums.SixJoined
