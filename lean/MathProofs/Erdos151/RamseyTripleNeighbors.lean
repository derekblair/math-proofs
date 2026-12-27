import MathProofs.Erdos151.RamseyExcessDegree

/-! At the three limiting excesses, count neighbors carrying three
marks by comparing the degree deficit with its rounded version. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

def triples (L : Point → Label) := univ.filter fun x => (L x).card = 3

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

theorem mem_triple : x ∈ triples L ↔ (L x).card = 3 := by simp [triples]

def Extreme (m t p s : ℕ) : Prop :=
  (m = 252 ∧ s+2*t+p = 76) ∨ ((m = 254 ∨ m = 256) ∧ m+2*(s+2*t+p) = 408)

structure Profile (A : SimpleGraph Point) (L : Point → Label) : Prop where
  rows : Rows A L
  size : 8 ≤ (triples L).card ∧ (triples L).card ≤ 9
  private_min : 14 ≤ (once L).card
  small : ∀ x, (L x).card ≤ 3
  six : ∀ x ∈ triples L, (neighborsIn A univ x).card = 6
  one : ∀ x, 1 ≤ (neighborsIn A (triples L) x).card
  two : ∀ x, 2 ≤ (L x).card → 2 ≤ (neighborsIn A (triples L) x).card

private theorem count_triples (small : ∀ x, (L x).card ≤ 3) :
    (∑ x, (L x).card) + 2 * (blank L).card + (once L).card = 68 + (triples L).card := by
  have each (y : Point) (_ : y ∈ univ) :
      (L y).card + 2 * zeroWt (L y).card + (if y ∈ once L then 1 else 0) =
        2 + (if y ∈ triples L then 1 else 0) := by
    have := small y
    simp only [zeroWt,mem_once,mem_triple]
    split_ifs <;> omega
  have total := sum_congr rfl each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  exact total

private theorem neighbor_sum (A : SimpleGraph Point) (L : Point → Label) (x : Point) :
    (∑ y ∈ neighborsIn A univ x, if y ∈ triples L then 1 else 0) =
      (neighborsIn A (triples L) x).card := by
  have eq : (neighborsIn A univ x).filter (· ∈ triples L) = neighborsIn A (triples L) x := by
    ext y
    rw [mem_filter,mem_neighbors,mem_neighbors]
    exact ⟨fun ⟨⟨_,a⟩,i⟩ => ⟨i,a⟩,fun ⟨i,a⟩ => ⟨⟨mem_univ _,a⟩,i⟩⟩
  rw [← card_filter,eq]

/-- At degrees six through eight the doubled cut floor plus eighteen
times the degree is always 274. -/
private theorem deficit_line (h : Thin A univ 8) (x : Point)
    (lo : 6 ≤ (neighborsIn A univ x).card) :
    274 + 2 * rowsum A univ x ≤ mass A univ + 18 * (neighborsIn A univ x).card := by
  have table : ∀ d ≤ 8, 6 ≤ d → 274 ≤ 18*d + 2*DeepFloors.raised (33-d) := by
    decide +kernel
  have size : 33 - (neighborsIn A univ x).card = (dual A univ x).card := by
    have t := dual_size (G := A) (mem_univ x)
    rw [card_univ,Fintype.card_fin] at t
    omega
  have line := table _ (h.deg (mem_univ x)) lo
  rw [size] at line
  have := DeepFloors.raised_floor h (by simp) (mem_univ x)
  have := h.mass_split (mem_univ x)
  omega

private theorem neighbors126 (h : Rows A L) (m : mass A univ = 252)
    (deg : TripleDegrees A L 7) (x : Point)
    (exact_sum : (∑ y ∈ neighborsIn A univ x, rounded (neighborsIn A univ y).card) =
      needed (neighborsIn A univ x).card) :
    1 ≤ (neighborsIn A (triples L) x).card ∧
      (2 ≤ (L x).card → 2 ≤ (neighborsIn A (triples L) x).card) := by
  have each (y) (_ : y ∈ neighborsIn A univ x) :
      8 ≤ (neighborsIn A univ y).card + rounded (neighborsIn A univ y).card +
        (if y ∈ triples L then 1 else 0) := by
    have := deg y
    simp only [rounded,mem_triple]
    split <;> omega
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,neighbor_sum,exact_sum] at total
  have := deg x
  have cap := h.degree x
  have upper := h.thin.deg (mem_univ x)
  have line := deficit_line h.thin x (by omega)
  unfold rowsum at line
  unfold needed at total
  split_ifs at total <;> omega

private theorem neighbors127_128 (h : Rows A L) (m : mass A univ ≤ 256)
    (deg : TripleDegrees A L 8) (x : Point) :
    1 ≤ (neighborsIn A (triples L) x).card ∧
      (2 ≤ (L x).card → 2 ≤ (neighborsIn A (triples L) x).card) := by
  have each (y) (_ : y ∈ neighborsIn A univ x) :
      8 ≤ (neighborsIn A univ y).card + 2 * (if y ∈ triples L then 1 else 0) := by
    have := deg y
    simp only [mem_triple]
    split <;> omega
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,neighbor_sum] at total
  have := deg x
  have cap := h.degree x
  have upper := h.thin.deg (mem_univ x)
  have line := deficit_line h.thin x (by omega)
  unfold rowsum at line
  omega

theorem profile (h : Rows A L) (e : Extreme (mass A univ) (blank L).card (once L).card
    (∑ x, (L x).card)) : Profile A L := by
  have data : TripleDegrees A L 7 ∧ ∀ x, 1 ≤ (neighborsIn A (triples L) x).card ∧
      (2 ≤ (L x).card → 2 ≤ (neighborsIn A (triples L) x).card) := by
    rcases e with ⟨m,a⟩|⟨m,a⟩
    · obtain ⟨deg,eq⟩ := equality126 h m a
      exact ⟨deg,fun y => neighbors126 h m deg y (eq y)⟩
    have top : mass A univ ≤ 256 := by omega
    have deg := equality127_128 h top a
    refine ⟨?_,neighbors127_128 h top deg⟩
    intro y
    have := deg y
    omega
  have small (y) : (L y).card ≤ 3 := by have := data.1 y; omega
  have count := count_triples small
  have few := h.blanks.excludes (ramsey_four _)
  have budget := h.budget
  unfold Extreme at e
  refine ⟨h,by omega,by omega,small,?_,fun y => (data.2 y).1,fun y => (data.2 y).2⟩
  intro y i
  have := data.1 y
  have := mem_triple.mp i
  omega

end Erdos151.MarkSums.TripleBlocks
