import MathProofs.Erdos151.RamseyLoss95
import MathProofs.Erdos151.RamseyStageBridge99

/-! At 131 edges, use a separate copy test on cuts with 68 edges.
A graph without a copy must then have many 69-edge cuts. Restrict
the possible label counts by the parity of the low-degree subgraph. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Endpoint99
open Frozen WalkDeficit TripleBlocks

def At131 : Prop :=
  ∀ {X : Point → Finset Point} (r : ResidualGraph 131 131 X) (x : Point),
    cut68 r.graph univ x → Contains34 X

open Window96 ActiveCuts.RowMasks.CutSearch in
theorem At131.of_stages
    (small : Rank99.Stages (Fin 34) 6 25 68 10 through76 (actualAt 55))
    (large : ∀ p ∈ above76, highStageAt 55 p.1 p.2) : At131 := by
  intro X r v cut
  have size := dual_size (G := r.graph) (mem_univ v)
  rw [card_univ,Fintype.card_fin,cut.1] at size
  have n : (dual r.graph univ v).card = 25 := by omega
  have h := r.thin34.away (mem_univ v)
  by_cases best : Window94.Minimum r.graph (dual r.graph univ v) 10 through76
  · obtain ⟨g,pass,f,layout⟩ := Rank99.assemble small h n cut.2 best
    exact of_actual (t := 55) r v cut layout pass
  obtain ⟨_,p,i,j⟩ := priority h n cut.2 best
  exact high_copy_of_stages (t := 55) large r v cut.1 cut.2 p i j

def Cuts69 (A : SimpleGraph Point) : Prop :=
  ∀ x, (neighborsIn A univ x).card = 8 → 138 ≤ mass A (dual A univ x)

def roots (A : SimpleGraph Point) :=
  univ.filter fun x => (neighborsIn A univ x).card = 8 ∧ mass A (dual A univ x) = 138

theorem cuts (first : Copy67) (nextCut : At131) {X : Point → Finset Point}
    (r : ResidualGraph 131 131 X) (out : ¬ Contains34 X) : Cuts69 r.graph := by
  intro x d
  have := first.cuts r out x d
  obtain ⟨_,even⟩ := mass_even r.graph (dual r.graph univ x)
  by_contra! small
  exact out (nextCut r x ⟨d,by omega⟩)

variable {A : SimpleGraph Point}

private theorem need (h : Thin A univ 8) (m : mass A univ = 262)
    (c : Cuts69 A) (x : Point) :
    1 ≤ (∑ y ∈ neighborsIn A univ x, loss A y) ∧
    ((neighborsIn A univ x).card = 8 →
      2 ≤ (∑ y ∈ neighborsIn A univ x, loss A y) ∧
      (x ∉ roots A → 3 ≤ ∑ y ∈ neighborsIn A univ x, loss A y)) := by
  have i := mem_univ x
  have size := dual_size (G := A) i
  rw [card_univ,Fintype.card_fin] at size
  have := around h x
  have := h.mass_split i
  have := min_five h x
  have := h.deg i
  rcases (show (neighborsIn A univ x).card = 5 ∨ (neighborsIn A univ x).card = 6 ∨
      (neighborsIn A univ x).card = 7 ∨ (neighborsIn A univ x).card = 8 by omega) with d|d|d|d
  · have := (active_inputs (V := Point)).at28 (h.away i) (by omega)
    omega
  · have := (h.away i).floor84 (by omega)
    omega
  · have := h.seven76 (by simp) i d
    omega
  have := c x d
  obtain ⟨_,even⟩ := mass_even A (dual A univ x)
  refine ⟨by omega,fun _ => ⟨by omega,fun no => ?_⟩⟩
  have ne : mass A (dual A univ x) ≠ 138 := fun eq =>
    no (mem_filter.mpr ⟨i,d,eq⟩)
  omega

set_option maxHeartbeats 1600000 in
theorem degrees (h : Thin A univ 8) (m : mass A univ = 262) (c : Cuts69 A) :
    (fiveSet95 A).card = 0 ∧ (sixes A).card ≤ 2 ∧
      12 + 5*(sixes A).card + (if (sixes A).card = 1 then 1 else 0) ≤ (roots A).card := by
  let T := univ.filter fun x => (neighborsIn A univ x).card < 8
  let w := fun x => min 2 (loss A x)
  let u := fun x => ∑ y ∈ neighborsIn A univ x, w y
  have size : T.card + 2*(fiveSet95 A).card + (sixes A).card = 10 := by
    have line : ∀ d ≤ 8, 5 ≤ d →
        (if d < 8 then 1 else 0) + 2*(if d = 5 then 1 else 0) +
          (if d = 6 then 1 else 0) + d = 8 := by decide
    have t := sum_congr (s₁ := univ) rfl fun x i => line _ (h.deg i) (min_five h x)
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
      card_univ,Fintype.card_fin] at t
    unfold mass at m
    unfold T fiveSet95 sixes
    omega
  have total : (∑ x, u x) + 11*(fiveSet95 A).card + 2*(sixes A).card = 70 := by
    have line : ∀ d ≤ 8, 5 ≤ d →
        d * min 2 (8-d) + 7*d + 11*(if d = 5 then 1 else 0) +
          2*(if d = 6 then 1 else 0) = 56 := by decide
    have t := sum_congr (s₁ := univ) rfl fun x i => line _ (h.deg i) (min_five h x)
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
      card_univ,Fintype.card_fin] at t
    unfold mass at m
    unfold u
    rw [TripleWalks.by_middle]
    unfold w loss fiveSet95 sixes
    omega
  have hit (x : Point) : 1 ≤ (neighborsIn A T x).card := by
    by_contra! small
    have zero (y) (i : y ∈ neighborsIn A univ x) : loss A y = 0 := by
      unfold loss
      by_contra ne
      have j : y ∈ T := mem_filter.mpr ⟨mem_univ _,by omega⟩
      have k : y ∈ neighborsIn A T x := mem_neighbors.mpr ⟨j,(mem_neighbors.mp i).2⟩
      have := card_pos.mpr (show (neighborsIn A T x).Nonempty from ⟨y,k⟩)
      omega
    have t := (need h m c x).1
    rw [sum_congr rfl zero,sum_const_zero] at t
    omega
  have internal : T.card ≤ mass A T := by
    have t := sum_le_sum (s := T) fun x _ => hit x
    simpa only [sum_const,smul_eq_mul,mul_one,mass] using t
  have paid : mass A T + (sixes A).card ≤ ∑ x ∈ T, u x := by
    have each (y) (i : y ∈ T) :
        (neighborsIn A T y).card + (if y ∈ sixes A then 1 else 0) ≤
          (neighborsIn A T y).card * w y := by
      have low := (mem_filter.mp i).2
      have := hit y
      by_cases d : (neighborsIn A univ y).card = 6
      · rw [ite_eq_left (mem_sixes.mpr d),show w y = 2 by unfold w loss; omega]
        omega
      rw [ite_eq_right (fun j => d (mem_sixes.mp j)),add_zero]
      have pos : 1 ≤ w y := by unfold w loss; omega
      simpa only [mul_one] using Nat.mul_le_mul_left (neighborsIn A T y).card pos
    have sub : sixes A ⊆ T := fun y j =>
      mem_filter.mpr ⟨mem_univ _,by rw [mem_sixes.mp j]; decide⟩
    have t := sum_le_sum each
    rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub] at t
    unfold u
    rw [TripleWalks.by_middle]
    exact t.trans (sum_le_sum_of_subset (subset_univ T))
  have high (x) (i : x ∈ univ \ T) : (neighborsIn A univ x).card = 8 := by
    have := h.deg (mem_univ x)
    have no := (mem_sdiff.mp i).2
    simp only [T,mem_filter,mem_univ,true_and] at no
    omega
  have two (x) (i : x ∈ univ \ T) : 2 ≤ u x := by
    by_cases big : ∃ y ∈ neighborsIn A univ x, 2 ≤ loss A y
    · obtain ⟨y,j,b⟩ := big
      have p := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) j
      rwa [show w y = 2 from min_eq_left b] at p
    push Not at big
    unfold u
    rw [sum_congr (s₁ := neighborsIn A univ x) rfl fun y j =>
      (show w y = loss A y from min_eq_right (big y j).le)]
    exact ((need h m c x).2 (high x i)).1
  have bank := sum_le_sum two
  rw [sum_const,smul_eq_mul] at bank
  have n := card_sdiff_add_card_eq_card (subset_univ T)
  rw [card_univ,Fintype.card_fin] at n
  have balance := sum_sdiff (f := u) (subset_univ T)
  obtain ⟨_,even⟩ := mass_even A T
  have no5 : (fiveSet95 A).card = 0 := by omega
  refine ⟨no5,by omega,?_⟩
  have exactWeight (y : Point) : w y = loss A y := by
    have ne : (neighborsIn A univ y).card ≠ 5 := by
      intro d
      have j : y ∈ fiveSet95 A := mem_filter.mpr ⟨mem_univ _,d⟩
      rw [card_eq_zero.mp no5] at j
      exact notMem_empty _ j
    have := min_five h y
    exact min_eq_right (by unfold loss; omega)
  have more (x) (i : x ∈ univ \ T) :
      3 ≤ u x + (if x ∈ roots A then 1 else 0) := by
    split
    · have := two x i
      omega
    next no =>
      unfold u
      simp only [exactWeight,add_zero]
      exact ((need h m c x).2 (high x i)).2 no
  have count := sum_le_sum more
  rw [sum_const,smul_eq_mul,sum_add_distrib,← card_filter,filter_mem_eq_inter] at count
  have := card_le_card (show (univ \ T) ∩ roots A ⊆ roots A from inter_subset_right)
  split <;> omega

def profiles := forty131.filter fun z => decide (z.2.2 + 2*z.1 + z.2.1 ≤ 70)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem size : profiles.length = 19 ∧ profiles.Nodup := by decide +kernel

set_option synthInstance.maxSize 2048 in
theorem reduce (first : Copy67) (nextCut : At131) (test : Endpoint117 131 profiles) :
    Endpoint117 131 forty131 := by
  intro X r out L inv listed shape degree p budget seven old price sat upper floor charge contacts
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have m := r.mass_eq.trans (le_antisymm r.upper r.lower)
    obtain ⟨none,few,_⟩ := degrees r.thin34 m (cuts first nextCut r out)
    have bound := excess130 (of_layer r ok)
    have limit : (∑ x, (L x).card) + 2*(blank L).card + (once L).card ≤ 70 := by omega
    have i : ((blank L).card,(once L).card,∑ x, (L x).card) ∈ profiles :=
      List.mem_filter.mpr ⟨listed,decide_eq_true limit⟩
    exact ok.symm.trans (test X r out L inv i shape degree p budget seven old price sat upper
      floor charge contacts)

end Erdos151.MarkSums.Endpoint99
