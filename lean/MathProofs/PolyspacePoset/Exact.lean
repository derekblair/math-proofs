import MathProofs.PolyspacePoset.Counter

/-! The outer midpoint join on a poset and its dual. The target is
specified independently by filtering permutations of the original labels. -/

namespace PolyspacePoset

open Finset

variable {α : Type*} [DecidableEq α] [PartialOrder α]
variable {P Q A : Finset α} {w : List α}

/-- A permutation of P with no inverted comparison. -/
noncomputable def extensions (P : Finset α) : Finset (List α) := by
  classical
  exact (arrangements P).filter (fun w => w.Pairwise (fun x y => ¬ y < x))

theorem mem_extensions :
    w ∈ extensions P ↔ w.Nodup ∧ w.toFinset = P ∧ w.Pairwise (fun x y => ¬ y < x) := by
  classical
  simp only [extensions,mem_filter,mem_arrangements,and_assoc]

theorem full_words (f : Family Q A) : words Q A A.card = extensions (Q ∪ A) := by
  have dis : Disjoint Q A := disjoint_left.mpr fun x hx ha => f.apart x ha hx
  ext w
  rw [mem_words, mem_extensions]
  constructor
  · intro h
    refine ⟨h.good.nodup,?_,List.Pairwise.imp (fun {_ _} e => e.2) h.good⟩
    apply eq_of_subset_of_card_le
    · exact fun x hx => mem_union.mpr (h.allowed x (List.mem_toFinset.mp hx))
    · rw [List.toFinset_card_of_nodup h.good.nodup, h.size, card_union_of_disjoint dis]
  · rintro ⟨hn,he,hp⟩
    refine ⟨List.Pairwise.and hn hp,?_,?_,?_⟩
    · intro x hx
      exact List.mem_toFinset.mp (he.symm ▸ mem_union_left A hx)
    · intro x hx
      exact mem_union.mp (he ▸ List.mem_toFinset.mpr hx)
    · rw [← List.toFinset_card_of_nodup hn,he,card_union_of_disjoint dis]

/-- Recover the conventional sum over selected k-subsets, with no
factor for automorphisms or unlabelled isomorphism classes. -/
theorem row_subsets (f : Family Q A) (k : ℕ) :
    countRow Q A k =
      ∑ S ∈ A.powersetCard k, (extensions (Q ∪ S)).card := by
  have distinct (S : Finset α) (hs : S ⊆ A) : Disjoint Q S :=
    disjoint_left.mpr fun x hx e => f.apart x (hs e) hx
  have he : words Q A k =
      (A.powersetCard k).biUnion (fun S => extensions (Q ∪ S)) := by
    ext w
    rw [mem_words,mem_biUnion]
    constructor
    · intro h
      let S := w.toFinset \ Q
      have sub : S ⊆ A := by
        intro x hx
        obtain ⟨a,b⟩ := mem_sdiff.mp hx
        exact (h.allowed x (List.mem_toFinset.mp a)).resolve_left b
      have eq : w.toFinset = Q ∪ S := by
        have incl : Q ⊆ w.toFinset := fun x hx => List.mem_toFinset.mpr (h.core x hx)
        rw [union_comm]
        exact (sdiff_union_of_subset incl).symm
      have sz : S.card = k := by
        have a := List.toFinset_card_of_nodup h.good.nodup
        rw [eq,card_union_of_disjoint (distinct S sub),h.size] at a
        omega
      exact ⟨S,mem_powersetCard.mpr ⟨sub,sz⟩,
        mem_extensions.mpr ⟨h.good.nodup,eq,List.Pairwise.imp (fun {_ _} e => e.2) h.good⟩⟩
    · rintro ⟨S,hs,hw⟩
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
      rw [← full_words (f.restrict (Subset.refl _) sub),mem_words] at hw
      exact ⟨hw.good,hw.core,fun x hx => (hw.allowed x hx).imp id (fun e => sub e),
        hw.size.trans (by rw [sz])⟩
  unfold countRow
  rw [he,card_biUnion]
  intro S hs T ht ne
  apply disjoint_left.mpr
  intro w hw hw'
  have eq := (mem_extensions.mp hw).2.1.symm.trans (mem_extensions.mp hw').2.1
  apply ne
  ext x
  by_cases hx : x ∈ Q
  · have a := disjoint_left.mp (distinct S (mem_powersetCard.mp hs).1) hx
    have b := disjoint_left.mp (distinct T (mem_powersetCard.mp ht).1) hx
    simp [a,b]
  · simpa [hx] using (show x ∈ Q ∪ S ↔ x ∈ Q ∪ T by rw [eq])

theorem plain_words (P : Finset α) : countRow P ∅ 0 = (extensions P).card := by
  simpa [countRow] using congrArg Finset.card (full_words (Family.empty P))

/-- Reverse the word and the order together. -/
theorem reverse_extension (h : w ∈ extensions P) :
    (w.reverse : List αᵒᵈ) ∈ extensions (α := αᵒᵈ) P := by
  obtain ⟨hn,he,hp⟩ := mem_extensions.mp h
  apply mem_extensions.mpr
  refine ⟨List.nodup_reverse.mpr hn,?_,?_⟩
  · change w.reverse.toFinset = P
    simpa using he
  · change List.Pairwise (fun x y : α => ¬ x < y) w.reverse
    rw [List.pairwise_reverse]
    exact hp

theorem dual_card (P : Finset α) :
    (extensions (α := αᵒᵈ) P).card = (extensions P).card := by
  symm
  apply card_bij (fun w _ => (w.reverse : List αᵒᵈ))
  · exact fun _ h => reverse_extension h
  · exact fun _ _ _ _ e => List.reverse_injective e
  · intro w hw
    exact ⟨w.reverse, reverse_extension hw, List.reverse_reverse w⟩

variable [DecidableLT α]

/-- The full-word split is the zero-optional, zero-degree specialization. -/
theorem outer_split (P : Finset α) :
    (extensions P).card = ∑ I ∈ ideals P (P.card / 2),
      (extensions I).card * (extensions (P \ I)).card := by
  by_cases hp : P = ∅
  · subst P
    have base : (extensions (∅ : Finset α)).card = 1 := by
      rw [← plain_words, countRow_emptyCore (Family.empty _)]
      simp
    have iz : ideals (∅ : Finset α) 0 = {∅} := by
      ext L
      rw [mem_ideals, mem_singleton]
      exact ⟨fun h => card_eq_zero.mp h.size,
        fun e => e.symm ▸ ⟨empty_subset _,card_empty,by simp⟩⟩
    simp [iz,base]
  · have h := card_pos.mpr (nonempty_iff_ne_empty.mpr hp)
    rw [← plain_words, countRow_split (Family.empty P) (d := P.card / 2) (by omega)]
    simp [combine, early, plain_words]

def maxima (P : Finset α) : Finset α :=
  P.filter fun x => ∀ y ∈ P, ¬ x < y

theorem top_family (P : Finset α) : Family (P \ maxima P) (maxima P) := by
  refine ⟨fun _ hx e => (mem_sdiff.mp e).2 hx,?_⟩
  intro x hx y hy
  exact (mem_filter.mp hx).2 y
    (hy.elim (fun h => (mem_sdiff.mp h).1) (fun h => (mem_filter.mp h).1))

def fromTop (xs : List α) (P : Finset α) : ℕ :=
  let A := maxima P
  entry (counter (P \ A) A xs) A.card

theorem fromTop_correct {xs : List α} (hn : xs.Nodup) (hs : P ⊆ xs.toFinset) :
    fromTop xs P = (extensions P).card := by
  have sub : maxima P ⊆ P := filter_subset _ _
  unfold fromTop
  rw [counter_correct hn (sdiff_subset.trans hs) (top_family P), full_words (top_family P),
    sdiff_union_of_subset sub]

/-- Enumerate input labels in any order. Repeated occurrences denote the same label. -/
def exactCount (labels : List α) : ℕ :=
  let P := labels.toFinset
  let xs := labels.dedup
  sweep xs P (P.card / 2) (fun I n =>
    n + fromTop xs I * fromTop (α := αᵒᵈ) xs (P \ I)) 0

/-- End-to-end value correctness, including the empty poset. -/
theorem exactCount_correct (labels : List α) :
    exactCount labels = (extensions labels.toFinset).card := by
  let P := labels.toFinset
  let xs := labels.dedup
  have hn : xs.Nodup := List.nodup_dedup _
  have sub : P ⊆ xs.toFinset := List.toFinset_dedup.symm.le
  let step := fun (I : Finset α) (n : ℕ) =>
    n + fromTop xs I * fromTop (α := αᵒᵈ) xs (P \ I)
  let cost := fun I => (extensions I).card * (extensions (P \ I)).card
  have inc (I) (hi : Ideal P I (P.card / 2)) (n : ℕ) :
      id (step I n) = id n + cost I := by
    have hright : (P \ I : Finset αᵒᵈ) ⊆ (xs : List αᵒᵈ).toFinset :=
      sdiff_subset.trans sub
    have hr : fromTop (α := αᵒᵈ) xs (P \ I) = (extensions (P \ I)).card :=
      (fromTop_correct (α := αᵒᵈ) (P := P \ I) (xs := xs) hn hright).trans (dual_card (α := α) (P \ I))
    unfold step cost id
    rw [fromTop_correct hn (hi.sub.trans sub),hr]
  rw [outer_split]
  have e := sweep_sum hn sub step id cost inc 0
  rw [id, id, Nat.zero_add] at e
  exact e

end PolyspacePoset
