import MathProofs.Erdos151.RamseyTwoSmall

/-! A repeated pair on two groups of size three must use at
least three contacts with the five blanks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {z : Fin 34}

/-- Adjoining two copies leaves cap three on the two private groups
and all blanks missed by both. Keep the actual sizes of the groups. -/
theorem Frozen.Rows.repeated_pair (h : Rows A L) {v : Fin 6} (ne : w ≠ v)
    {x y} (diff : x ≠ y) (ex : L x = {w,v}) (ey : L y = {w,v}) :
    (blank L).card + (group L w).card + (group L v).card ≤
      8 + (neighborsIn A (blank L) x).card + (neighborsIn A (blank L) y).card := by
  let H := neighborsIn A (blank L) x ∪ neighborsIn A (blank L) y
  let D := blank L \ H
  have s : D ⊆ blank L := sdiff_subset
  have thin : Thin A (D ∪ (group L w ∪ group L v)) 3 := by
    refine ⟨(h.thin.restrict (subset_univ _)).tf,?_⟩
    intro I u i
    have info (z) (m : z ∈ I) :
        L z ⊆ {w,v} ∧ (L z).card ≤ 1 ∧ ¬ A.Adj x z ∧ ¬ A.Adj y z := by
      rcases mem_union.mp (u m) with d|p
      · have f := card_eq_zero.mp (mem_filter.mp (s d)).2
        have no := (mem_sdiff.mp d).2
        rw [f,card_empty]
        exact ⟨empty_subset _,by decide,fun e => no (mem_union_left _
          (mem_neighbors.mpr ⟨s d,e⟩)),fun e => no (mem_union_right _ (mem_neighbors.mpr ⟨s d,e⟩))⟩
      have sub : L z ⊆ {w,v} := by
        rcases mem_union.mp p with t|t <;> rw [(mem_filter.mp t).2] <;> simp
      have one : (L z).card = 1 := by
        rcases mem_union.mp p with t|t <;> rw [(mem_filter.mp t).2,card_singleton]
      obtain ⟨c,t⟩ := card_pos.mp (show 0 < (L z).card by omega)
      exact ⟨sub,one.le,fun e => disjoint_left.mp (h.apart _ _ e) (ex.symm.subset (sub t)) t,
        fun e => disjoint_left.mp (h.apart _ _ e) (ey.symm.subset (sub t)) t⟩
    have no (z) (ez : L z = {w,v}) : z ∉ I := by
      intro m
      have t := (info z m).2.1
      rw [ez,card_pair_eq_two_iff.mpr ne] at t
      omega
    have j : Independent A (insert x (insert y I)) := by
      apply (i.insert_with (fun z m => (info z m).2.2.2)).insert_with
      intro z m
      rcases mem_insert.mp m with rfl|t
      · exact fun e => disjoint_left.mp (h.apart _ _ e)
          (ex.symm.subset (mem_insert_self _ _)) (ey.symm.subset (mem_insert_self _ _))
      exact (info z t).2.2.1
    have t := h.pair_bound (a := w) (b := v) j (by
      intro z m
      rcases mem_insert.mp m with rfl|p
      · exact ex.subset
      rcases mem_insert.mp p with rfl|q
      · exact ey.subset
      exact (info z q).1)
    rw [card_insert_of_notMem (show x ∉ insert y I from fun p =>
      (mem_insert.mp p).elim diff (no x ex)),card_insert_of_notMem (no y ey)] at t
    omega
  have n := thin.excludes (ramsey_four _)
  have d := disjoint_union_right.mpr
    ⟨(blank_disjoint L w).mono_left s,(blank_disjoint L v).mono_left s⟩
  rw [card_union_of_disjoint d,card_union_of_disjoint (groups_disjoint ne)] at n
  have r := card_sdiff_of_subset (show H ⊆ blank L from union_subset (filter_subset _ _)
    (filter_subset _ _))
  have le := card_union_le (neighborsIn A (blank L) x) (neighborsIn A (blank L) y)
  unfold D H at *
  omega

variable {v : Fin 6} (h : TwoSmall A L w v)
include h

theorem Frozen.TwoSmall.repeated {x y} (diff : x ≠ y) (ex : L x = {w,v}) (ey : L y = {w,v}) :
    3 ≤ (neighborsIn A (blank L) x).card + (neighborsIn A (blank L) y).card := by
  have := h.toRows.repeated_pair h.ne diff ex ey
  rw [h.blanks5,h.first,h.second] at this
  omega

theorem Frozen.TwoSmall.private_hit (few : links A (blank L) (group L w) ≤ 3)
    (zero : links A (offRow L v) (blank L) = 0)
    (small : links A (twice L) (blank L) ≤ 2)
    (two : ∀ i, (L i).card ≤ 2) : False := by
  let E := (blank L).filter fun x => (neighborsIn A (group L w) x).card = 0
  have many : 1 < E.card := by
    have each (x) (_ : x ∈ blank L) :
        1 ≤ (if (neighborsIn A (group L w) x).card = 0 then 1 else 0) +
          (neighborsIn A (group L w) x).card := by split <;> omega
    have t := sum_le_sum each
    rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib,← card_filter,h.blanks5] at t
    change 5 ≤ E.card + links A (blank L) (group L w) at t
    omega
  have shared (x) (m : x ∈ E) : ∃ z ∈ twice L, L z = {w,v} ∧ A.Adj z x := by
    obtain ⟨p,k⟩ := mem_filter.mp m
    obtain ⟨z,u⟩ := h.covers w x p
    obtain ⟨r,e⟩ := mem_neighbors.mp u
    have a := (mem_filter.mp r).2
    have sz : (L z).card = 2 := by
      by_contra bad
      have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr a)
        (show (L z).card ≤ ({w} : Finset (Fin 6)).card by rw [card_singleton]; have := two z; omega)
      have u := card_pos.mpr (show (neighborsIn A (group L w) x).Nonempty from
        ⟨z,mem_neighbors.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq.symm⟩,e⟩⟩)
      omega
    have t : z ∈ twice L := mem_filter.mpr ⟨mem_univ _,sz⟩
    have b : v ∈ L z := by
      by_contra out
      have l := single_le_sum (f := fun i => (neighborsIn A (blank L) i).card)
        (fun _ _ => Nat.zero_le _) (show z ∈ offRow L v from mem_filter.mpr ⟨t,out⟩)
      have pos := card_pos.mpr (show (neighborsIn A (blank L) z).Nonempty from
        ⟨x,mem_neighbors.mpr ⟨p,e.symm⟩⟩)
      unfold links at zero
      omega
    exact ⟨z,t,(eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr b))
      (by rw [sz,card_pair_eq_two_iff.mpr h.ne])).symm,e.symm⟩
  obtain ⟨x,m,y,u,diff⟩ := one_lt_card.mp many
  obtain ⟨i,p,l,r⟩ := shared x m
  obtain ⟨j,q,k,t⟩ := shared y u
  have same : i = j := by
    by_contra ne
    have a := h.repeated ne l k
    have y := single_le_sum (f := fun z => (neighborsIn A (blank L) z).card)
      (fun _ _ => Nat.zero_le _) (show j ∈ (twice L).erase i from mem_erase.mpr ⟨Ne.symm ne,q⟩)
    rw [links,← add_sum_erase _ _ p] at small
    omega
  subst j
  have dis : Disjoint E (group L w) := (blank_disjoint L w).mono_left (filter_subset _ _)
  have no (z) (b : z ∈ E) (a) (f : a ∈ group L w) (e : A.Adj z a) : False :=
    (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp (mem_filter.mp b).2))
      ⟨a,mem_neighbors.mpr ⟨f,e⟩⟩
  have ind := ((h.private_part w).2.insert_with (no y u)).insert_with (x := x) (by
    intro a f
    rcases mem_insert.mp f with rfl|g
    · exact h.thin.tf (mem_univ i) (mem_univ x) (mem_univ _) r t
    exact no x m a g)
  have z := (h.private_part w).1.cap _ (insert_subset (mem_union_left _ (mem_filter.mp m).1)
    (insert_subset (mem_union_left _ (mem_filter.mp u).1) subset_union_right)) ind
  rw [card_insert_of_notMem (show x ∉ insert y (group L w) from fun b =>
    (mem_insert.mp b).elim diff (disjoint_left.mp dis m)),
    card_insert_of_notMem (disjoint_left.mp dis u),h.first] at z
  omega

end Erdos151
