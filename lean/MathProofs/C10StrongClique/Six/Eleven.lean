import MathProofs.C10StrongClique.Six.Complete

/-! Delete a minimum-degree vertex. In the only remaining closure cases
it sees all but at most one of its neighbors in the minimum-degree class.
Summing the cut then forces too many edges on the other side. -/

namespace C10Profile.Six
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem parts (H : SimpleGraph V) [DecidableRel H.Adj] {S A : Finset V} (inc : A ⊆ S) (x : V) :
    num H S x = num H A x + num H (S \ A) x := by
  unfold num
  rw [← card_union_of_disjoint (by simp [Finset.disjoint_left]; grind),← inter_union_distrib_left,
    union_sdiff_of_subset inc]

private theorem neighbors (e : Example G H 6) {S : Finset V} (n : S.card = 11)
    (dense : edges H S = 29) {w : V} (hw : w ∈ S)
    (min : ∀ v ∈ S, num H S w ≤ num H S v) (lo : 3 ≤ num H S w) (hi : num H S w ≤ 5) :
    4 ≤ num H S w ∧ num H S w ≤ num H (S.filter fun z => num H S z = num H S w) w + 1 := by
  let m := num H S w
  let T := S.erase w
  have size : T.card = 10 := by unfold T; rw [card_erase_of_mem hw,n]
  have eq : 29 = edges H T + m := dense.symm.trans (remove H S w hw)
  have out : num H T w = m := by
    unfold m T num
    rw [inter_erase,erase_eq_of_notMem (by simp)]
  have free := e.free.pull H (Function.Embedding.refl V) (fun _ _ a => e.sub a)
  obtain ⟨N,r,p⟩ := extend free T size
  let A := T.filter fun z => (N z).card ≤ r
  have a : r ≤ A.card := p.many
  have inc : A ⊆ T := filter_subset _ _
  have sub : T ⊆ S := erase_subset _ _
  have small (z) (h : z ∈ A) : num H T z ≤ r :=
    (card_le_card (p.le z (inc h))).trans (mem_filter.mp h).2
  have lift (z : V) : num H S z = num H T z + if H.Adj z w then 1 else 0 := by
    unfold num T
    rw [inter_erase]
    split
    · exact (card_erase_add_one (mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr ‹_›,hw⟩)).symm
    · rw [erase_eq_of_notMem (by simp [‹¬ H.Adj z w›]),Nat.add_zero]
  have top (z) (h : z ∈ A) : num H S z ≤ r+1 := by
    have := small z h
    rw [lift]; split <;> omega
  have low : m ≤ r+1 := by
    obtain ⟨x,hx,l⟩ := p.low
    exact (min x (sub hx)).trans (top x (mem_filter.mpr ⟨hx,l.le⟩))
  have range := p.small
  change 3 ≤ m at lo
  change m ≤ 5 at hi
  have k := card_le_card inc
  have b := cost H T A inc e.bound small
  have good : r+1 = m ∧ 4 ≤ m := by
    have two : 2 ≤ r := by omega
    interval_cases r
    · have u : w ∉ A := fun h => (mem_erase.mp (inc h)).1 rfl
      have l := cost H S (insert w A) (insert_subset_iff.mpr ⟨hw,inc.trans sub⟩)
        e.bound (b := 3) (by
          intro z hz
          rcases mem_insert.mp hz with rfl|h
          · exact low
          · exact top z h)
      rw [card_insert_of_notMem u,n] at l
      omega
    · omega
    · by_cases y : m ≤ 4
      · exact (no_four e size (by omega) (show w ∉ T by simp [T]) (by omega) p).elim
      omega
  refine ⟨good.2,?_⟩
  have left : A ⊆ H.neighborFinset w ∩ S.filter (fun z => num H S z = m) := by
    intro z hz
    have s := sub (inc hz)
    have t : m ≤ num H S z := min z s
    have q := small z hz
    have h := lift z
    have adj : H.Adj z w := by by_contra bad; rw [ite_eq_right bad] at h; omega
    exact mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr adj.symm,
      mem_filter.mpr ⟨s,by rw [ite_eq_left adj] at h; omega⟩⟩
  exact good.1.symm.le.trans (Nat.add_le_add_right (a.trans (card_le_card left)) _)

theorem eleven (e : Example G H 6) (S : Finset V) (n : S.card = 11) : edges H S ≤ 28 := by
  by_contra! big
  have total' := total H S
  rw [e.count] at total'
  have dense : edges H S = 29 := by omega
  obtain ⟨w,hw,min⟩ := exists_min_image S (num H S) (card_pos.mp (by omega))
  let m := num H S w
  have hi : m ≤ 5 := by
    have l := sum_le_sum min
    rw [sum_const,smul_eq_mul,n,twice] at l
    unfold m; omega
  have lo : 3 ≤ m := by
    by_contra! h
    have t := remove H S w hw
    have k : (S.erase w).card = 10 := by rw [card_erase_of_mem hw,n]
    have b := lower e (S.erase w)
    unfold m at h
    have := ten e _ k (by omega)
    omega
  have l : 4 ≤ m := (neighbors e n dense hw min lo hi).1
  let A := S.filter fun z => num H S z = m
  have inc : A ⊆ S := filter_subset _ _
  have close (z) (hz : z ∈ A) : num H (S \ A) z ≤ 1 := by
    obtain ⟨s,h⟩ := mem_filter.mp hz
    have t := (neighbors e n dense s (fun x hx => h.le.trans (min x hx))
      (lo.trans h.ge) (h.le.trans hi)).2
    rw [h] at t
    have a := parts H inc z
    change m ≤ num H A z + 1 at t
    omega
  have b := sum_le_sum close
  rw [sum_const,smul_eq_mul,mul_one,cross] at b
  have val : ∑ z ∈ A, num H S z = A.card*m := by
    rw [sum_congr rfl (g := fun _ => m) (fun _ h => (mem_filter.mp h).2),sum_const,smul_eq_mul]
  have t := sum_sdiff inc (f := num H S)
  rw [val,twice,dense] at t
  have u := sum_congr (s₁ := S \ A) rfl (fun z _ => parts H inc z)
  rw [sum_add_distrib,twice] at u
  have six (v) (_ : v ∈ S \ A) : num H S v ≤ 6 := (mono_num H).trans (e.bound v)
  have room := sum_le_sum six
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset inc,n] at room
  have size := card_le_card inc
  have lc : A.card ≥ m := by
    have a := close w (mem_filter.mpr ⟨hw,rfl⟩)
    have v := parts H inc w
    have p : num H A w + 1 ≤ A.card := by
      have s : insert w (H.neighborFinset w ∩ A) ⊆ A :=
        insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hw,rfl⟩,inter_subset_right⟩
      simpa [num] using card_le_card s
    unfold m; omega
  have sm := seven_set e (S \ A) (by rw [card_sdiff_of_subset inc]; omega)
  have cl := choose_bound H (S \ A)
  rw [card_sdiff_of_subset inc,n] at cl
  rcases (show m = 4 ∨ m = 5 by omega) with h|h
  · rw [h] at t
    have four : A.card = 4 := by omega
    rw [u] at t
    omega
  · have f := sum_le_sum (s := S \ A) (f := fun _ => 6) (g := num H S) (by
      intro z hz
      obtain ⟨s,q⟩ := mem_sdiff.mp hz
      have i : m ≤ num H S z := min z s
      have j : num H S z ≠ m := fun g => q (mem_filter.mpr ⟨s,g⟩)
      omega)
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset inc,n] at f
    rw [h] at t
    have eight : A.card = 8 := by omega
    rw [eight] at cl
    norm_num [Nat.choose] at cl
    rw [u] at t
    omega

end C10Profile.Six
