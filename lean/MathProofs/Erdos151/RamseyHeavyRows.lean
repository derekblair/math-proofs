import MathProofs.Erdos151.RamseyMarkWeights

/-! At most one edge below the weighted triangle-free maximum, for
total weight nine or ten, every independent set of at least three
positive vertices has a common neighbor of positive weight. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums

def supportOf (w : Point → ℕ) := univ.filter fun x => 0 < w x

namespace Heavy
variable {A : SimpleGraph Point} {w : Point → ℕ} {U X Y S : Finset Point}

def load (A : SimpleGraph Point) (w : Point → ℕ) (U : Finset Point) (x : Point) :=
  ∑ y ∈ neighborsIn A U x, w y

def total (A : SimpleGraph Point) (w : Point → ℕ) (U X : Finset Point) :=
  ∑ x ∈ X, w x * load A w U x

theorem restrict_total (A : SimpleGraph Point) (w : Point → ℕ) :
    total A w (supportOf w) (supportOf w) = weighted A w := by
  have out (x) (n : x ∉ supportOf w) : w x = 0 := by
    have : ¬ 0 < w x := fun p => n (mem_filter.mpr ⟨mem_univ _,p⟩)
    omega
  have each (x : Point) : load A w (supportOf w) x = load A w univ x := by
    apply sum_subset (filter_subset_filter _ (subset_univ _))
    intro y m n
    exact out y fun p => n (mem_neighbors.mpr ⟨p,(mem_neighbors.mp m).2⟩)
  unfold total weighted
  simp_rw [each]
  simp only [← mul_sum]
  exact sum_subset (subset_univ _) (fun x _ n => by rw [out x n,zero_mul])

theorem max_cost (le : ∀ x ∈ X, load A w U x ≤ ∑ y ∈ Y, w y) :
    total A w U X ≤ (∑ x ∈ X, w x) * ∑ y ∈ Y, w y := by
  unfold total
  rw [sum_mul]
  exact sum_le_sum fun x m => Nat.mul_le_mul_left _ (le x m)

/-- If every vertex misses a positive vertex on the other side,
the loss is at least the weight of the first side. -/
theorem find_full (sub : ∀ x ∈ X, neighborsIn A U x ⊆ Y)
    (pos : ∀ y ∈ Y, 0 < w y)
    (tight : (∑ x ∈ X, w x) * (∑ y ∈ Y, w y) < total A w U X + ∑ x ∈ X, w x) :
    ∃ x ∈ X, Y ⊆ neighborsIn A U x := by
  by_contra no
  have each (x) (m : x ∈ X) : load A w U x + 1 ≤ ∑ y ∈ Y, w y := by
    have missing : ∃ y ∈ Y, y ∉ neighborsIn A U x := by
      by_contra! all
      exact no ⟨x,m,fun y h => all y h⟩
    obtain ⟨y,i,n⟩ := missing
    have t := sum_le_sum_of_subset (f := w) (insert_subset i (sub x m))
    rw [sum_insert n] at t
    have := pos y i
    unfold load
    omega
  have t := sum_le_sum fun x m => Nat.mul_le_mul_left (w x) (each x m)
  simp only [Nat.mul_add,mul_one,sum_add_distrib,← sum_mul] at t
  exact (not_lt_of_ge t) tight

/-- An independent set crossing a bipartition costs the product of
its two part sizes in missing edges. -/
theorem loss (sub : ∀ x ∈ X, neighborsIn A U x ⊆ Y)
    (px : ∀ x ∈ X, 0 < w x) (py : ∀ y ∈ Y, 0 < w y) (ind : Independent A S) :
    total A w U X + (X ∩ S).card * (Y ∩ S).card ≤
      (∑ x ∈ X, w x) * ∑ y ∈ Y, w y := by
  have each (x) (m : x ∈ X) :
      w x * load A w U x + (if x ∈ S then (Y ∩ S).card else 0) ≤
        w x * ∑ y ∈ Y, w y := by
    by_cases i : x ∈ S
    · have sep : Disjoint (neighborsIn A U x) (Y ∩ S) := by
        apply disjoint_left.mpr
        exact fun y u v => ind i (mem_inter.mp v).2 (mem_neighbors.mp u).2
      have t := sum_le_sum_of_subset (f := w) (union_subset (sub x m) inter_subset_left
        : neighborsIn A U x ∪ (Y ∩ S) ⊆ Y)
      rw [sum_union sep] at t
      have low := sum_le_sum (s := Y ∩ S) (fun y u => show 1 ≤ w y from py y (mem_inter.mp u).1)
      rw [sum_const,smul_eq_mul,mul_one] at low
      have bound := Nat.mul_le_mul_left (w x) t
      rw [Nat.mul_add] at bound
      have := Nat.mul_le_mul_right (∑ y ∈ Y ∩ S, w y) (show 1 ≤ w x from px x m)
      rw [one_mul] at this
      rw [if_pos i]
      unfold load
      omega
    rw [if_neg i,add_zero]
    exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (sub x m))
  have t := sum_le_sum each
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,← sum_mul] at t
  exact t

set_option maxHeartbeats 800000 in
theorem common {limit : ℕ} (tf : TriangleFreeOn A univ)
    (level : ((∑ x, w x) = 10 ∧ limit = 25) ∨ ((∑ x, w x) = 9 ∧ limit = 20))
    (many : 2 * limit ≤ weighted A w + 2) (sub : S ⊆ supportOf w) (ind : Independent A S)
    (size : 3 ≤ S.card) : ∃ x ∈ supportOf w, ∀ y ∈ S, A.Adj x y := by
  let U := supportOf w
  have pos (x) (m : x ∈ U) : 0 < w x := (mem_filter.mp m).2
  have same : (∑ x ∈ U, w x) = ∑ x, w x := by
    apply sum_subset (subset_univ U)
    intro x _ n
    have : ¬ 0 < w x := fun p => n (mem_filter.mpr ⟨mem_univ _,p⟩)
    omega
  rw [← restrict_total] at many
  change 2 * limit ≤ total A w U U + 2 at many
  have low : 20 ≤ limit := by omega
  have top : (∑ x ∈ U, w x) ≤ 10 := by omega
  have square : (∑ x ∈ U, w x)^2 ≤ 4 * limit + 1 := by
    rw [same]
    rcases level with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
  have live : U.Nonempty := card_pos.mp (by
    have n : S.card ≤ U.card := card_le_card sub
    omega)
  obtain ⟨v,_,mx⟩ := exists_max_image U (load A w U) live
  let B := neighborsIn A U v
  let C := U \ B
  have bu : B ⊆ U := filter_subset _ _
  have cu : C ⊆ U := sdiff_subset
  have cover : C ∪ B = U := sdiff_union_of_subset bu
  have maxB (x) (i : x ∈ U) : load A w U x ≤ ∑ y ∈ B, w y := mx x i
  have big := (max_cost maxB).trans (Nat.mul_le_mul_right _ top)
  have eq : (∑ x ∈ C, w x) + (∑ x ∈ B, w x) = ∑ x ∈ U, w x := sum_sdiff bu
  have cap := product_bound (∑ x ∈ C, w x) (∑ x ∈ B, w x)
  rw [eq] at cap
  have split : total A w U C + total A w U B = total A w U U :=
    sum_sdiff (f := fun x => w x * load A w U x) bu
  have ib : Independent A B := (neighbors_independent tf (mem_univ v)).subset
    (filter_subset_filter _ (subset_univ _))
  have bc (x) (i : x ∈ B) : neighborsIn A U x ⊆ C := fun y j =>
    mem_sdiff.mpr ⟨(mem_neighbors.mp j).1,fun k => ib i k (mem_neighbors.mp j).2⟩
  have highC := max_cost (X := C) (fun x i => maxB x (cu i))
  have nearB : limit ≤ total A w U B + 2 := by omega
  have nearC : limit ≤ total A w U C + 2 := by
    have h := max_cost (A := A) (U := U) (w := w) (X := B) (Y := C)
      (fun x i => sum_le_sum_of_subset (bc x i))
    rw [mul_comm] at h
    omega
  obtain ⟨x,bx,full⟩ := find_full bc (fun y i => pos y (cu i)) (by rw [mul_comm]; omega)
  have ic : Independent A C := (neighbors_independent tf (mem_univ x)).subset
    (full.trans (filter_subset_filter _ (subset_univ _)))
  have cb (y) (i : y ∈ C) : neighborsIn A U y ⊆ B := by
    intro z j
    by_contra n
    exact ic i (mem_sdiff.mpr ⟨(mem_neighbors.mp j).1,n⟩) (mem_neighbors.mp j).2
  have cLarge : 3 ≤ ∑ y ∈ C, w y := by
    by_contra! small
    have bound : ∀ c b : ℕ, c ≤ 2 → c + b ≤ 10 → c * b ≤ 16 := by
      intro c b h t
      interval_cases c <;> omega
    have := bound (∑ y ∈ C, w y) (∑ y ∈ B, w y) (by omega) (by omega)
    omega
  obtain ⟨y,cy,allB⟩ := find_full cb (fun z i => pos z (bu i)) (by omega)
  have parts : (C ∩ S).card + (B ∩ S).card = S.card := by
    have dis : Disjoint C B := sdiff_disjoint
    have separate : Disjoint (C ∩ S) (B ∩ S) := dis.mono inter_subset_left inter_subset_left
    rw [← card_union_of_disjoint separate,
      ← union_inter_distrib_right,cover,inter_eq_right.mpr sub]
  by_cases left : (C ∩ S).card = 0
  · refine ⟨y,cu cy,fun z i => (mem_neighbors.mp (allB ?_)).2⟩
    by_contra n
    have j : z ∈ C ∩ S := mem_inter.mpr ⟨mem_sdiff.mpr ⟨sub i,n⟩,i⟩
    rw [card_eq_zero.mp left] at j
    exact notMem_empty _ j
  by_cases right : (B ∩ S).card = 0
  · refine ⟨x,bu bx,fun z i => (mem_neighbors.mp (full (mem_sdiff.mpr ⟨sub i,?_⟩))).2⟩
    intro j
    have k : z ∈ B ∩ S := mem_inter.mpr ⟨j,i⟩
    rw [card_eq_zero.mp right] at k
    exact notMem_empty _ k
  have l := loss bc (fun z i => pos z (bu i)) (fun z i => pos z (cu i)) ind
  have r := loss cb (fun z i => pos z (cu i)) (fun z i => pos z (bu i)) ind
  rw [mul_comm (B ∩ S).card, mul_comm (∑ z ∈ B, w z)] at l
  have large : 2 ≤ (C ∩ S).card * (B ∩ S).card := by
    by_cases two : 2 ≤ (C ∩ S).card
    · exact (show 2 ≤ 2 * 1 by decide).trans (Nat.mul_le_mul two (by omega))
    exact (show 2 ≤ 1 * 2 by decide).trans (Nat.mul_le_mul (by omega) (by omega))
  omega

end Heavy
end Erdos151.MarkSums
