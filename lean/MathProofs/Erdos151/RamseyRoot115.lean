import MathProofs.Erdos151.RamseyCutRoot115
import MathProofs.Erdos151.RamseyUnmarked112

/-! At 131 the search can omit all roots having one six among the rows.
The two budgets now need only exclusions for cuts whose internal edges
are all critical in the full graph. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Roots115
open Envelope113 Roots114 Parity103 Parity104

variable {A : SimpleGraph P} {v : P} {X : P → Finset P}

def shortRows (A : SimpleGraph P) (v : P) :=
  (neighborsIn A univ v).filter fun x => deg A x = 7

def candidates (A : SimpleGraph P) (k : ℕ) :=
  (roots A).filter fun v => (shortRows A v).card = k

def hard (A : SimpleGraph P) (k : ℕ) :=
  (candidates A k).filter (Essential A)

private theorem row_count (h : Thin A univ 8)
    (low : ∀ y ∈ neighborsIn A univ v, 7 ≤ deg A y) :
    (shortRows A v).card = load A v := by
  have line (y) (i : y ∈ neighborsIn A univ v) :
      loss A y = if deg A y = 7 then 1 else 0 := by
    have top : deg A y ≤ 8 := h.deg (mem_univ y)
    have := low y i
    change 8 - deg A y = _
    split <;> omega
  rw [load,sum_congr rfl line,← card_filter]
  rfl

theorem two_rows (h : Thin A univ 8) (m : mass A univ = 262)
    (seven : CutFloor103.At A 7 152) (eight : CutFloor103.At A 8 138) :
    (sixes A).card ≤ 2 ∧
    6 ≤ 12 + (∑ x, extra (loss A x)) - 6*(sixes A).card ∧
    12 + (∑ x, extra (loss A x)) - 6*(sixes A).card ≤ (candidates A 2).card := by
  have few : (sixes A).card ≤ 2 := by
    apply Few107.few h m
    · intro x d
      have := seven x d
      have := Parity104.split h x
      omega
    intro x d
    have := eight x d
    have := Parity104.split h x
    omega
  have base := twelve h m seven eight
  have extra6 : (∑ x ∈ sixes A, extra (loss A x)) ≤ ∑ x, extra (loss A x) :=
    sum_le_sum_of_subset (subset_univ _)
  have six (x) (i : x ∈ sixes A) : (neighborsIn A univ x).card = 6 :=
    (mem_filter.mp i).2
  have charge (x) (i : x ∈ sixes A) : extra (loss A x) = 3 := by rw [loss,six x i]; rfl
  rw [sum_congr rfl charge,sum_const,smul_eq_mul] at extra6
  let U := (sixes A).biUnion (neighborsIn A univ)
  have bound : U.card ≤ (sixes A).card * 6 :=
    card_biUnion_le_card_mul _ _ 6 (fun x i => (six x i).le)
  have sub : roots A ⊆ candidates A 2 ∪ U := by
    intro x i
    obtain ⟨d,c⟩ := (mem_filter.mp i).2
    have total : load A x = 2 := by have := Parity104.split h x; omega
    apply mem_union.mpr
    apply or_iff_not_imp_right.mpr
    intro no
    refine mem_filter.mpr ⟨i,(row_count h ?_).trans total⟩
    intro y j
    have le : loss A y ≤ load A x := single_le_sum (f := loss A) (fun _ _ => Nat.zero_le _) j
    have ne : deg A y ≠ 6 := by
      intro eq
      exact no (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,eq⟩,
        mem_neighbors.mpr ⟨mem_univ _,(mem_neighbors.mp j).2.symm⟩⟩)
    change 8 - deg A y ≤ load A x at le
    omega
  have := (card_le_card sub).trans (card_union_le _ _)
  exact ⟨few,by omega,by omega⟩

theorem one_row (h : Thin A univ 8) (m : mass A univ = 264)
    (low : ∀ x, 7 ≤ deg A x) : candidates A 1 = roots A := by
  refine Subset.antisymm (filter_subset _ _) ?_
  intro x i
  refine mem_filter.mpr ⟨i,?_⟩
  obtain ⟨d,c⟩ := (mem_filter.mp i).2
  rw [row_count h (fun y _ => low y)]
  have := Parity104.split h x
  omega

/-- Each vertex sees at most seven roots. When all losses are at most
one, it sees at most six. -/
theorem touched (h : Thin A univ 8) (m : mass A univ = 262)
    (seven : CutFloor103.At A 7 152) (eight : CutFloor103.At A 8 138)
    (x : P) :
    (neighborsIn A (roots A) x).card ≤ 7 ∧
    ((∀ v, 7 ≤ deg A v) → (neighborsIn A (roots A) x).card ≤ 6) := by
  have bound : deg A x ≤ 8 := h.deg (mem_univ x)
  have balance := Parity104.split h x
  have mid : deg A x = 7 → 152 ≤ mass A (dual A univ x) := seven x
  have hi : deg A x = 8 → 138 ≤ mass A (dual A univ x) := eight x
  have paid (k : ℕ) (cap : ∀ v, loss A v ≤ k) :
      load A x + k * (neighborsIn A (roots A) x).card ≤ k * deg A x := by
    have line (y) (_ : y ∈ neighborsIn A univ x) :
        loss A y + k * (if y ∈ roots A then 1 else 0) ≤ k := by
      split
      next i =>
        have d := (mem_filter.mp i).2.1
        change 8 - deg A y + k * 1 ≤ k
        omega
      simpa using cap y
    have all := sum_le_sum line
    have eq : (neighborsIn A univ x).filter (· ∈ roots A) = neighborsIn A (roots A) x := by
      ext y
      simp only [mem_filter,mem_neighbors,mem_univ,true_and,and_comm]
    rw [sum_add_distrib,← mul_sum,← card_filter,eq,sum_const,smul_eq_mul,mul_comm _ k] at all
    exact all
  have p := paid 8 (fun v => Nat.sub_le _ _)
  refine ⟨by omega,?_⟩
  intro low
  have q := paid 1 (fun v => by change 8 - deg A v ≤ 1; have := low v; omega)
  omega

def AllCritical (A : SimpleGraph P) : Prop :=
  ∀ a b, A.Adj a b → ∃ I : Finset P, I.card = 9 ∧ Independent (strike A a b) I

/-- More than twelve roots force a witness on every edge. A vertex of
degree at most six contributes at least three extra roots. -/
theorem critical131 (h : Thin A univ 8) (m : mass A univ = 262)
    (seven : CutFloor103.At A 7 152) (eight : CutFloor103.At A 8 138)
    (all : ∀ v ∈ roots A, Essential A v) (more : 12 < (roots A).card) : AllCritical A := by
  intro a b e
  obtain ⟨pa,qa⟩ := touched h m seven eight a
  obtain ⟨pb,qb⟩ := touched h m seven eight b
  have big : (neighborsIn A (roots A) a ∪ neighborsIn A (roots A) b).card < (roots A).card := by
    have total := card_union_le (neighborsIn A (roots A) a) (neighborsIn A (roots A) b)
    by_cases low : ∀ y, 7 ≤ deg A y
    · specialize qa low
      specialize qb low
      omega
    push Not at low
    obtain ⟨y,small⟩ := low
    have credit : 3 ≤ extra (loss A y) := by
      have le : 2 ≤ loss A y := by change 2 ≤ 8 - deg A y; omega
      have prod := Nat.mul_le_mul le (show 3 ≤ loss A y + 1 by omega)
      unfold extra
      omega
    have cost : extra (loss A y) ≤ ∑ x, extra (loss A x) :=
      single_le_sum (f := fun x => extra (loss A x)) (fun _ _ => Nat.zero_le _) (mem_univ y)
    have := twelve h m seven eight
    omega
  obtain ⟨v,i,j⟩ := exists_mem_notMem_of_card_lt_card big
  have n := not_or.mp (mt mem_union.mpr j)
  have l : ¬ A.Adj a v := fun edge => n.1 (mem_neighbors.mpr ⟨i,edge⟩)
  have r : ¬ A.Adj b v := fun edge => n.2 (mem_neighbors.mpr ⟨i,edge⟩)
  exact all v i a (mem_dual.mpr ⟨mem_univ _,fun eq => r (eq ▸ e.symm),fun t => l t.symm⟩)
    b (mem_dual.mpr ⟨mem_univ _,fun eq => l (eq ▸ e),fun t => r t.symm⟩) e

def Cover : Prop :=
  ∀ G : SimpleGraph P, Thin G univ 8 → CutFloor103.At G 8 138 →
    (mass G univ = 262 → CutFloor103.At G 7 152 → (sixes G).card ≤ 2 →
      (12 < (roots G).card → AllCritical G) →
      (hard G 2).card < 12 + (∑ x, extra (loss G x)) - 6*(sixes G).card) ∧
    (mass G univ = 264 → (∀ x, 7 ≤ deg G x) → (hard G 1).card < 4)

private theorem all_hard {lo hi : ℕ} (test : Expanded) (r : ResidualGraph lo hi X)
    (lo' : 260 ≤ mass r.graph univ) (hi' : mass r.graph univ ≤ 264)
    (out : ¬ Contains34 X) (k : ℕ) : hard r.graph k = candidates r.graph k := by
  refine Subset.antisymm (filter_subset _ _) ?_
  intro v i
  exact mem_filter.mpr ⟨i,essential test r r.thin34 lo' hi' out (mem_filter.mp i).1⟩

theorem copy131 (test : Expanded) (cover : Cover) (r : ResidualGraph 131 131 X)
    (seven : CutFloor103.At r.graph 7 152) (eight : CutFloor103.At r.graph 8 138) :
    Contains34 X := by
  have m : mass r.graph univ = 262 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  obtain ⟨few,_,n⟩ := two_rows r.thin34 m seven eight
  by_contra out
  have all := critical131 r.thin34 m seven eight
    (fun _ i => essential test r r.thin34 (by omega) (by omega) out i)
  have lt := (cover r.graph r.thin34 eight).1 m seven few all
  rw [all_hard test r (by omega) (by omega) out] at lt
  exact (not_lt_of_ge n) lt

theorem copy132 (test : Expanded) (cover : Cover) (r : ResidualGraph 132 132 X)
    (eight : CutFloor103.At r.graph 8 138) (low : ∀ x, 7 ≤ deg r.graph x)
    (four : Special114.Four69 r.graph) : Contains34 X := by
  have m : mass r.graph univ = 264 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  have lt := (cover r.graph r.thin34 eight).2 m low
  by_contra out
  rw [all_hard test r (by omega) (by omega) out,one_row r.thin34 m low] at lt
  exact (not_lt_of_ge (show 4 ≤ (roots r.graph).card from four)) lt

end Erdos151.Roots115
