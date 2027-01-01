import MathProofs.Erdos151.RamseyHeavyRows
import MathProofs.Erdos151.RamseyMarkSums

/-! Equality in the weighted triangle-free bound at total weight ten
forces every positive vertex to see weight five. A label of size at
least three cannot do so if five private groups are full. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

namespace Heavy

set_option maxHeartbeats 800000 in
theorem load_five {w : Point → ℕ} (tf : TriangleFreeOn A univ)
    (ten : (∑ y, w y) = 10) (tight : 50 ≤ weighted A w) (pos : x ∈ supportOf w) :
    5 ≤ load A w (supportOf w) x := by
  let U := supportOf w
  have size : (∑ y ∈ U, w y) = 10 := by
    refine Eq.trans (sum_subset (subset_univ U) ?_) ten
    intro y _ no
    exact Nat.eq_zero_of_not_pos fun p => no (mem_filter.mpr ⟨mem_univ _,p⟩)
  rw [← restrict_total] at tight
  change 50 ≤ total A w U U at tight
  obtain ⟨v,_,mx⟩ := exists_max_image U (load A w U) ⟨x,pos⟩
  let B := neighborsIn A U v
  let C := U \ B
  have sub : B ⊆ U := filter_subset _ _
  have ind : Independent A B := (neighbors_independent tf (mem_univ v)).subset
    (filter_subset_filter _ (subset_univ _))
  have high (y) (m : y ∈ U) : load A w U y ≤ ∑ z ∈ B, w z := mx y m
  have cu : C ⊆ U := sdiff_subset
  have c := max_cost (X := C) fun y i => high y (cu i)
  have b : total A w U B ≤ (∑ y ∈ B, w y) * ∑ y ∈ C, w y := by
    apply max_cost
    intro y i
    unfold load
    apply sum_le_sum_of_subset
    intro z j
    exact mem_sdiff.mpr ⟨(mem_neighbors.mp j).1,fun k => ind i k (mem_neighbors.mp j).2⟩
  rw [mul_comm] at b
  have cut : total A w U C + total A w U B = total A w U U :=
    sum_sdiff (f := fun y => w y * load A w U y) sub
  have both : (∑ y ∈ C, w y) + (∑ y ∈ B, w y) = 10 := (sum_sdiff (f := w) sub).trans size
  have table : ∀ a ≤ 10, ∀ d ≤ 10, a+d = 10 → 50 ≤ 2*(a*d) → d = 5 := by decide +kernel
  have half := table (∑ y ∈ C, w y) (by omega) (∑ y ∈ B, w y) (by omega) both (by omega)
  by_contra! low
  change load A w U x < 5 at low
  have each (y) (i : y ∈ U) : w y * load A w U y ≤ w y * 5 :=
    Nat.mul_le_mul_left _ ((high y i).trans half.le)
  have lt := sum_lt_sum each ⟨x,pos,Nat.mul_lt_mul_of_pos_left low (mem_filter.mp pos).2⟩
  rw [← sum_mul,size] at lt
  exact (not_lt_of_ge tight) lt

end Heavy

/-- Count the slots used by the private group together with all
multiple labels in K containing the same mark. -/
theorem mark_slots (h : Rows A L) {K : Label}
    {S : Finset Point} (inside : ∀ y ∈ S, L y ⊆ K) (many : ∀ y ∈ S, 2 ≤ (L y).card)
    {a : Fin 6} (i : a ∈ K) :
    (S.filter fun y => a ∈ L y).card + (group L a).card ≤ 3 + K.card := by
  let T := S.filter fun y => a ∈ L y
  have both (y) (j : y ∈ T ∪ group L a) : a ∈ L y ∧ L y ⊆ K := by
    rcases mem_union.mp j with m|m
    · exact ⟨(mem_filter.mp m).2,inside y (mem_filter.mp m).1⟩
    rw [(mem_filter.mp m).2]
    exact ⟨mem_singleton_self _,singleton_subset_iff.mpr i⟩
  have ind : Independent A (T ∪ group L a) :=
    (h.row_ind a).subset fun y j => mem_filter.mpr ⟨mem_univ _,(both y j).1⟩
  have sub : (T ∪ group L a).biUnion L ⊆ K := by
    intro b j
    obtain ⟨y,m,k⟩ := mem_biUnion.mp j
    exact (both y m).2 k
  have dis : Disjoint T (group L a) := by
    apply disjoint_left.mpr
    intro y m j
    have n := many y (mem_filter.mp m).1
    rw [(mem_filter.mp j).2,card_singleton] at n
    omega
  have t := h.marks _ ind
  rw [card_union_of_disjoint dis] at t
  exact t.trans (Nat.add_le_add_left (card_le_card sub) _)

/-- Within a set of three marks, each full private group leaves room
for at most two further vertices carrying its mark. -/
theorem full_slots (h : Rows A L) {K : Label} (small : K.card ≤ 3)
    {S : Finset Point} (inside : ∀ y ∈ S, L y ⊆ K) (many : ∀ y ∈ S, 2 ≤ (L y).card)
    {a : Fin 6} (i : a ∈ K) (full : (group L a).card = 4) :
    (S.filter fun y => a ∈ L y).card ≤ 2 := by
  have := mark_slots h inside many i
  omega

/-- Ignore one mark, choosing the exceptional one whenever present.
Every unit of excess can be paid by an incidence at a remaining mark. -/
theorem small_load (h : Rows A L) {w : Fin 6} (groups : oneSmall L w)
    (big : 3 ≤ (L x).card) :
    Heavy.load A (fun y => extra (L y).card) (supportOf fun y => extra (L y).card) x ≤ 4 := by
  let K := (univ : Label) \ L x
  let S := neighborsIn A (supportOf fun y => extra (L y).card) x
  have small : K.card ≤ 3 := by
    unfold K
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have inside (y) (m : y ∈ S) : L y ⊆ K := fun _ j =>
    mem_sdiff.mpr ⟨mem_univ _,fun i => disjoint_left.mp
      (h.apart _ _ (mem_neighbors.mp m).2) i j⟩
  have many (y) (m : y ∈ S) : 2 ≤ (L y).card := by
    have : 0 < (L y).card - 1 := (mem_filter.mp (mem_neighbors.mp m).1).2
    omega
  obtain ⟨b,two,out⟩ : ∃ b, (K.erase b).card ≤ 2 ∧ w ∉ K.erase b := by
    by_cases i : w ∈ K
    · exact ⟨w,by rw [card_erase_of_mem i]; omega,notMem_erase _ _⟩
    by_cases k : K.Nonempty
    · obtain ⟨a,j⟩ := k
      exact ⟨a,by rw [card_erase_of_mem j]; omega,fun q => i (mem_erase.mp q).2⟩
    exact ⟨w,by rw [not_nonempty_iff_eq_empty.mp k]; simp,notMem_erase _ _⟩
  have pay (y) (m : y ∈ S) :
      extra (L y).card ≤ ∑ a ∈ K.erase b, if a ∈ L y then 1 else 0 := by
    rw [← card_filter]
    have sub : (L y).erase b ⊆ (K.erase b).filter fun a => a ∈ L y := by
      intro a i
      obtain ⟨ne,j⟩ := mem_erase.mp i
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,inside y m j⟩,j⟩
    refine le_trans ?_ (card_le_card sub)
    unfold extra
    by_cases j : b ∈ L y
    · rw [card_erase_of_mem j]
    rw [erase_eq_of_notMem j]
    omega
  have cap (a) (i : a ∈ K.erase b) : (S.filter fun y => a ∈ L y).card ≤ 2 :=
    full_slots h small inside many (mem_erase.mp i).2
      (groups.2 a (fun eq => out (eq ▸ i)))
  have counted := sum_le_sum pay
  rw [sum_comm] at counted
  have limit := sum_le_sum cap
  rw [sum_const,smul_eq_mul] at limit
  simp only [card_filter] at limit
  exact counted.trans (limit.trans (by omega))

end Erdos151.MarkSums
