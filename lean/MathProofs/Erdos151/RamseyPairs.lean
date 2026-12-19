import MathProofs.Erdos151.RamseyLinks

/-! The two private groups on a pair of marks have independence number
at most five. A vertex labeled by the pair lowers it to four on the
part of the empty group that misses that vertex. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b : Fin 6} {z : Fin 34}

theorem Frozen.Rows.pair_bound (h : Rows A L) {I : Finset (Fin 34)}
    (i : Independent A I) (s : ∀ x ∈ I, L x ⊆ {a,b}) : I.card ≤ 5 := by
  have sub : I.biUnion L ⊆ {a,b} := by
    intro u m
    obtain ⟨x,v,t⟩ := mem_biUnion.mp m
    exact s x v t
  have := card_le_card sub
  have := card_insert_le a ({b} : Finset (Fin 6))
  have := h.marks I i
  rw [card_singleton] at *
  omega

theorem Frozen.Profile.pair_unique (h : Profile A L) {w : Fin 34}
    (ez : L z = {a,b}) (ew : L w = {a,b}) (ne : a ≠ b) : z = w := by
  by_contra diff
  have avoid {x} (e : L x = {a,b}) : x ∉ group L a := by
    intro u
    have k := congrArg card (e.symm.trans (mem_filter.mp u).2)
    rw [card_pair_eq_two_iff.mpr ne,card_singleton] at k
    omega
  have az : a ∈ L z := ez.symm ▸ mem_insert_self _ _
  have aw : a ∈ L w := ew.symm ▸ mem_insert_self _ _
  have sub (x) (m : x ∈ insert z (insert w (group L a))) : a ∈ L x ∧ L x ⊆ {a,b} := by
    rcases mem_insert.mp m with rfl|v
    · exact ⟨az,ez.subset⟩
    rcases mem_insert.mp v with rfl|u
    · exact ⟨aw,ew.subset⟩
    rw [(mem_filter.mp u).2]
    exact ⟨mem_singleton_self _,singleton_subset_iff.mpr (mem_insert_self _ _)⟩
  have t := h.pair_bound (fun {_ _} u v e =>
    disjoint_left.mp (h.apart _ _ e) (sub _ u).1 (sub _ v).1) (fun x u => (sub x u).2)
  have out : z ∉ insert w (group L a) := fun v => (mem_insert.mp v).elim diff (avoid ez)
  rw [card_insert_of_notMem out,card_insert_of_notMem (avoid ew),h.size] at t
  omega

theorem Frozen.Rows.pair_edges (h : Rows A L) (ne : a ≠ b) :
    (group L a).card + (group L b).card ≤ 5 + links A (group L a) (group L b) := by
  let T := (group L a).filter fun x => (neighborsIn A (group L b) x).card = 0
  have sub : T ⊆ group L a := filter_subset _ _
  have dis := (groups_disjoint (L := L) ne).mono_left sub
  have ind : Independent A (T ∪ group L b) := by
    have free {x y} (u : x ∈ T) (v : y ∈ group L b) (e : A.Adj x y) : False :=
      (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp (mem_filter.mp u).2))
        ⟨y,mem_neighbors.mpr ⟨v,e⟩⟩
    intro x y u v e
    rcases mem_union.mp u with i|i <;> rcases mem_union.mp v with j|j
    · exact (h.private_part a).2 (sub i) (sub j) e
    · exact free i j e
    · exact free j i e.symm
    · exact (h.private_part b).2 i j e
  have t := h.pair_bound (a := a) (b := b) ind (by
    intro x u
    rcases mem_union.mp u with i|i
    · rw [(mem_filter.mp (sub i)).2]
      simp
    · rw [(mem_filter.mp i).2]
      simp)
  rw [card_union_of_disjoint dis] at t
  have each (x) (_ : x ∈ group L a) :
      1 ≤ (neighborsIn A (group L b) x).card +
        if (neighborsIn A (group L b) x).card = 0 then 1 else 0 := by split <;> omega
  have c := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_add_distrib,← card_filter] at c
  unfold links
  unfold T at t
  omega

theorem Frozen.Profile.three (h : Profile A L) (ne : a ≠ b) :
    3 ≤ links A (group L a) (group L b) := by
  have t := h.toRows.pair_edges ne
  rw [h.size,h.size] at t
  omega

theorem Frozen.Rows.lower (h : Rows A L) (ne : a ≠ b) (ez : L z = {a,b})
    {D : Finset (Fin 34)} (s : D ⊆ blank L) (no : ∀ x ∈ D, ¬ A.Adj z x) :
    Thin A (D ∪ (group L a ∪ group L b)) 4 := by
  refine ⟨(h.thin.restrict (subset_univ _)).tf,?_⟩
  intro I u i
  have info (x) (m : x ∈ I) : L x ⊆ {a,b} ∧ x ≠ z ∧ ¬ A.Adj z x := by
    rcases mem_union.mp (u m) with d|p
    · have f := card_eq_zero.mp (mem_filter.mp (s d)).2
      exact ⟨f.symm ▸ empty_subset _,fun e => by rw [e,ez] at f; simp at f,no x d⟩
    have one : (L x).card = 1 := by
      rcases mem_union.mp p with w|w <;> rw [(mem_filter.mp w).2,card_singleton]
    have diff : x ≠ z := by
      rintro rfl
      rw [ez,card_pair_eq_two_iff.mpr ne] at one
      omega
    have sub : L x ⊆ {a,b} := by
      rcases mem_union.mp p with w|w <;> rw [(mem_filter.mp w).2] <;> simp
    obtain ⟨c,t⟩ := card_pos.mp (show 0 < (L x).card by omega)
    exact ⟨sub,diff,fun e => disjoint_left.mp (h.apart z x e) (ez.symm.subset (sub t)) t⟩
  have t := h.pair_bound (i.insert_with fun x m => (info x m).2.2) (a := a) (b := b) (by
    intro x m
    rcases mem_insert.mp m with rfl|p
    · exact ez.subset
    · exact (info x p).1)
  rw [card_insert_of_notMem (fun v => (info z v).2.1 rfl)] at t
  omega

def Frozen.loss (A : SimpleGraph (Fin 34)) (L : Fin 34 → Finset (Fin 6)) (z : Fin 34) :=
  links A (neighborsIn A (blank L) z) (blank L)

def Frozen.extra (A : SimpleGraph (Fin 34)) (L : Fin 34 → Finset (Fin 6)) (a b : Fin 6) :=
  links A (group L a) (group L b) - 3

theorem Frozen.Profile.charge (h : Profile A L) (m : z ∈ twice L) :
    34 + 2 * loss A L z ≤
      (∑ a ∈ L z, ((∑ b ∈ L z, extra A L a b) + 2 * links A (group L a) (blank L))) +
      mass A (blank L) + 6 * (neighborsIn A (blank L) z).card := by
  obtain ⟨a,b,ne,ez⟩ := card_eq_two.mp (mem_filter.mp m).2
  let H := neighborsIn A (blank L) z
  let D := blank L \ H
  have sub : H ⊆ blank L := filter_subset _ _
  have s : D ⊆ blank L := sdiff_subset
  have eq : D ∪ H = blank L := sdiff_union_of_subset sub
  have dis : Disjoint D H := sdiff_disjoint
  have free : Independent A H :=
    (neighbors_independent h.thin.tf (mem_univ z)).subset
      (filter_subset_filter _ (subset_univ _))
  have bd : mass A D + 2 * links A H (blank L) = mass A (blank L) := by
    have zero := links_independent free
    have t := links_join (G := A) dis
    rw [eq,← links_self A H,zero] at t
    have u := links_split (G := A) (U := H) dis
    rw [eq,zero,links_flip A H D] at u
    omega
  have cap := h.lower ne ez s (fun x u e => (mem_sdiff.mp u).2 (mem_neighbors.mpr ⟨s u,e⟩))
  have ab := groups_disjoint (L := L) ne
  have d : Disjoint D (group L a ∪ group L b) :=
    disjoint_union_right.mpr ⟨(blank_disjoint L a).mono_left s,(blank_disjoint L b).mono_left s⟩
  have size : D.card + H.card = 4 := by rw [← card_union_of_disjoint dis,eq,h.four]
  have floor := (edge_bounds 4 (by decide) cap).2
  rw [card_union_of_disjoint d,card_union_of_disjoint ab,h.size,h.size] at floor
  have f : 40 ≤ mass A (D ∪ (group L a ∪ group L b)) + 10 * H.card := by
    generalize D.card = k at *
    have : k ≤ 4 := by omega
    interval_cases k <;> norm_num [edgeFloor,entry,coefficients,List.getD] at floor <;> omega
  have aa := links_independent (h.private_part a).2
  have bb := links_independent (h.private_part b).2
  rw [links_join d,links_join ab,← links_self A (group L a),← links_self A (group L b),
    aa,bb,links_flip A D,links_add ab] at f
  have saved (c : Fin 6) :
      links A (group L c) D + H.card ≤ links A (group L c) (blank L) := by
    have each (x) (w : x ∈ H) : 1 ≤ (neighborsIn A (group L c) x).card := by
      exact h.contact (sub w) (h.size c)
    have t := sum_le_sum each
    rw [sum_const,smul_eq_mul,mul_one] at t
    have part := links_split (G := A) (U := group L c) dis
    rw [eq,links_flip A _ H] at part
    rw [part]
    exact Nat.add_le_add_left t _
  have u := saved a
  have v := saved b
  rw [ez]
  simp only [sum_pair ne,extra,aa,bb,links_flip A (group L b) (group L a)]
  change 34 + 2 * links A H (blank L) ≤ _ + _ + 6 * H.card
  omega

end Erdos151
