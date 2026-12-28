import MathProofs.Erdos151.RamseySixReach

/-! For adjacent triples the distant doubles avoid both sides. When
both triples have degree five, a nonempty side requires at least
three distant doubles at its triple. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D Z : Finset Point} {x y u : Point}

theorem Reach.misses_sides (r : Reach A D x y) (e : A.Adj x y) :
    r.far ⊆ D \ (neighborsIn A D x ∪ neighborsIn A D y) := by
  intro z i
  refine mem_sdiff.mpr ⟨r.sub i,fun j => ?_⟩
  rcases mem_union.mp j with l|l
  · exact r.miss z i (mem_neighbors.mp l).2
  exact r.apart z i y e (mem_neighbors.mp l).2.symm

theorem Reach.outside_degree (r : Reach A D x y) (sub : r.far ⊆ Z)
    (hit : A.Adj x u) : (neighborsIn A Z u).card + r.far.card ≤ Z.card := by
  have inc : neighborsIn A Z u ⊆ Z \ r.far := by
    intro z m
    obtain ⟨i,a⟩ := mem_neighbors.mp m
    exact mem_sdiff.mpr ⟨i,fun j => r.apart z j u hit a.symm⟩
  have := card_le_card inc
  have := card_sdiff_add_card_eq_card sub
  omega

private theorem five_far (r : Reach A D x y) (e : A.Adj x y)
    (dy : (neighborsIn A univ y).card = 5) (m : u ∈ neighborsIn A D x) :
    3 ≤ r.far.card := by
  have := r.two
  by_contra! few
  have := r.mild (by omega) e
  have := card_pos.mpr (show (neighborsIn A D x).Nonempty from ⟨u,m⟩)
  omega

theorem joined_fives (tf : TriangleFreeOn A univ) (size : D.card = 6)
    (e : A.Adj x y) (dx : (neighborsIn A univ x).card = 5)
    (dy : (neighborsIn A univ y).card = 5) (r : Reach A D x y) (s : Reach A D y x)
    (many : 2 ≤ (neighborsIn A D x).card + (neighborsIn A D y).card) :
    4 * ((neighborsIn A D x).card + (neighborsIn A D y).card) + mass A D ≤ 22 := by
  let S := neighborsIn A D x ∪ neighborsIn A D y
  let Z := D \ S
  have sub : S ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have left : r.far ⊆ Z := r.misses_sides e
  have right : s.far ⊆ Z := by
    unfold Z S
    rw [union_comm]
    exact s.misses_sides e.symm
  have degree (u) (m : u ∈ S) : (neighborsIn A Z u).card + 3 ≤ Z.card := by
    rcases mem_union.mp m with i|i
    · have := r.outside_degree left (mem_neighbors.mp i).2
      have := five_far r e dy i
      omega
    have := s.outside_degree right (mem_neighbors.mp i).2
    have := five_far s e.symm dx i
    omega
  have cross := sum_le_sum degree
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at cross
  change links A S Z + S.card * 3 ≤ S.card * Z.card at cross
  have num : S.card = (neighborsIn A D x).card + (neighborsIn A D y).card :=
    card_union_of_disjoint (Eight128.apart tf e D)
  have part : Z.card + S.card = 6 := (card_sdiff_add_card_eq_card sub).trans size
  have split := links_join (G := A) (show Disjoint Z S from sdiff_disjoint)
  rw [show Z ∪ S = D from sdiff_union_of_subset sub,links_flip A Z S] at split
  have cap := LowPairs.mass_bound tf S
  have rest := LowPairs.mass_bound tf Z
  have low : 3 ≤ Z.card := by
    obtain ⟨u,i⟩ := card_pos.mp (show 0 < S.card by omega)
    have := degree u i
    omega
  have casesS : S.card = 2 ∧ Z.card = 4 ∨ S.card = 3 ∧ Z.card = 3 := by omega
  rcases casesS with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at cross <;> rw [i] at cap <;>
    rw [j] at rest <;> omega

end Erdos151.MarkSums.SixPairs
