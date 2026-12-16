import MathProofs.PolyspacePoset.Tag

/-! Resolve a maximal last endpoint in each half, and reverse the dual
extension of the right half. The outer split also covers empty halves. -/

namespace PolyspacePoset

open Finset

variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]
variable {P Q : Finset α} {w : List α} {xs : List α}

omit [DecidableLT α] in
theorem empty_extensions : extensions (∅ : Finset α) = {[]} := by
  ext w
  cases w <;> simp [mem_extensions]

omit [DecidableLT α] in
theorem extension_length (h : w ∈ extensions P) : w.length = P.card := by
  obtain ⟨hn,he,_⟩ := mem_extensions.mp h
  rw [← he,List.toFinset_card_of_nodup hn]

theorem maximal_last (h : w ∈ extensions P) (hp : P ≠ ∅) :
    ∃ z ∈ maxima P, w.getLast? = some z := by
  obtain ⟨_,he,hw⟩ := mem_extensions.mp h
  cases e : w.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at e
    exact False.elim (hp (by simpa [e] using he.symm))
  | some z =>
    refine ⟨z,mem_filter.mpr ⟨he ▸ List.mem_toFinset.mpr (List.mem_of_getLast? e),?_⟩,rfl⟩
    intro y hy
    have mem := List.mem_toFinset.mp (show y ∈ w.toFinset by rw [he]; exact hy)
    obtain ⟨p,rfl⟩ := List.getLast?_eq_some_iff.mp e
    rcases List.mem_append.mp mem with a|a
    · exact (List.pairwise_append.mp hw).2.2 y a z (by simp)
    · rw [List.mem_singleton.mp a]; exact lt_irrefl _

/-- Sum a function of the last label and the number of bumps. The tag
deletion pass uses the same core for every choice of terminal label. -/
def ends (xs : List α) (P : Finset α) (g : Option α → ℕ → ℕ) : ℕ :=
  if P = ∅ then g none 0 else
    let A := maxima P
    ∑ z ∈ A, terminal z (bins xs (P \ A) (A.erase z)) A.card fun u => g (some z) u.2.2

theorem ends_correct (hn : xs.Nodup) (hp : P ⊆ xs.toFinset) (g : Option α → ℕ → ℕ) :
    ends xs P g = ∑ w ∈ extensions P, g w.getLast? (bumps w) := by
  by_cases e : P = ∅
  · subst P
    simp [ends,empty_extensions,bumps]
  let A := maxima P
  have sub : maxima P ⊆ P := filter_subset _ _
  have h (z) (hz : z ∈ A) :
      terminal z (bins xs (P \ A) (A.erase z)) A.card (fun u => g (some z) u.2.2) =
        ∑ w ∈ extensions P, if w.getLast? = some z then g (some z) (bumps w) else 0 := by
    rw [bins_correct hn (sdiff_subset.trans hp)
      ((top_family P).restrict (Subset.refl _) (erase_subset z A)),
      terminal_scores (top_family P) hz, full_words (top_family P),sdiff_union_of_subset sub]
    rfl
  rw [ends,ite_eq_right e]
  change (∑ z ∈ A, _) = _
  rw [sum_congr rfl h,sum_comm]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨z,hz,hend⟩ := maximal_last hw e
  simp [hend,A,hz]

theorem dual_ends (hn : xs.Nodup) (hp : P ⊆ xs.toFinset) (g : Option α → ℕ → ℕ) :
    ends (α := αᵒᵈ) xs P g = ∑ w ∈ extensions P, g w.head? (bumps w) := by
  refine (ends_correct (α := αᵒᵈ) (P := P) (xs := xs) hn hp g).trans ?_
  symm
  apply sum_bij (fun w _ => (w.reverse : List αᵒᵈ))
  · exact fun _ h => reverse_extension h
  · exact fun _ _ _ _ e => List.reverse_injective e
  · exact fun w hw => ⟨w.reverse,reverse_extension hw,List.reverse_reverse w⟩
  · intro w _
    exact (congrArg₂ g List.getLast?_reverse (bumps_dual w)).symm

theorem plain_scores (Q : Finset α) (g : Key α → ℕ) :
    scores Q ∅ 0 g = ∑ w ∈ extensions Q, g (w.head?,w.getLast?,bumps w) := by
  have eq : words Q ∅ 0 = extensions Q := by simpa using full_words (Family.empty Q)
  rw [scores,eq]
  refine sum_congr rfl fun w hw => ?_
  have keep (o : Option α) (h : ∀ x, o = some x → x ∈ w) : token Q o = o := by
    cases o with
    | none => rfl
    | some a =>
      have m : a ∈ Q := by rw [← (mem_extensions.mp hw).2.1]; exact List.mem_toFinset.mpr (h a rfl)
      simp [token,m]
  rw [summary,keep _ (fun _ e => List.mem_of_head? e),keep _ (fun _ e => List.mem_of_getLast? e)]

theorem outer_score (P : Finset α) (g : ℕ → ℕ) :
    ∑ w ∈ extensions P, g (bumps w) = ∑ I ∈ ideals P (P.card/2),
      ∑ p ∈ extensions I, ∑ s ∈ extensions (P \ I),
        g (bumps p + bumps s + boundary p.getLast? s.head?) := by
  by_cases e : P = ∅
  · subst P
    have iz : ideals (∅ : Finset α) 0 = {∅} := by
      ext L
      rw [mem_ideals, mem_singleton]
      exact ⟨fun h => card_eq_zero.mp h.size,
        fun e => e.symm ▸ ⟨empty_subset _,card_empty,by simp⟩⟩
    simp [empty_extensions,iz,boundary,bumps]
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  have h := scores_split (Family.empty P) (d := P.card/2) (by omega) 0 (fun u => g u.2.2)
  simpa [plain_scores,splitScore,early,pull,glue] using h

def aggregate (labels : List α) (g : ℕ → ℕ) : ℕ :=
  let P := labels.toFinset
  let xs := labels.dedup
  sweep xs P (P.card/2) (fun I a => a +
    ends xs I fun x b => ends (α := αᵒᵈ) xs (P \ I) fun y c => g (b+c+boundary x y)) 0

theorem aggregate_correct (labels : List α) (g : ℕ → ℕ) :
    aggregate labels g = ∑ w ∈ extensions labels.toFinset, g (bumps w) := by
  let P := labels.toFinset
  let xs := labels.dedup
  have hn : xs.Nodup := List.nodup_dedup _
  have hp : P ⊆ xs.toFinset := List.toFinset_dedup.symm.le
  let step := fun (I : Finset α) (a : ℕ) => a +
    ends xs I fun x b => ends (α := αᵒᵈ) xs (P \ I) fun y c => g (b+c+boundary x y)
  let cost := fun I => ∑ p ∈ extensions I, ∑ s ∈ extensions (P \ I),
    g (bumps p + bumps s + boundary p.getLast? s.head?)
  have inc (I) (hi : Ideal P I (P.card/2)) (a : ℕ) :
      id (step I a) = id a + cost I := by
    unfold id step cost
    rw [ends_correct hn (hi.sub.trans hp)]
    exact congrArg (a + ·) (sum_congr rfl fun p _ => dual_ends hn (sdiff_subset.trans hp) _)
  rw [outer_score]
  have e := sweep_sum hn hp step id cost inc 0
  rw [id,id,Nat.zero_add] at e
  exact e

end PolyspacePoset
