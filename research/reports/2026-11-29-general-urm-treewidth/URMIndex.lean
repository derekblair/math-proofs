import URMUnrank

namespace URMUnrank
open Finset
variable {E : Type*} [DecidableEq E]

/-- In exclusion-first order each inclusion passes every solution in the
exclusion branch. A repeated or already decided edge adds no new choice. -/
def indexOf (count : Finset E → Finset E → ℕ) :
    List E → Finset E → Finset E → Finset E → ℕ
  | [], _, _, _ => 0
  | e :: es, R, A, M =>
    if e ∈ M then count R (A.erase e) + indexOf count es (insert e R) A M
    else indexOf count es R (A.erase e) M

variable {S : Finset (Finset E)} {count : Finset E → Finset E → ℕ}

theorem indexOf_spec (hc : ∀ R A, count R A = (fiber S R A).card)
    (es : List E) (R A : Finset E) (ha : A ⊆ R ∪ es.toFinset)
    (M : Finset E) (hm : M ∈ fiber S R A) :
    indexOf count es R A M < count R A ∧
      unrank count es R A (indexOf count es R A M) = M := by
  induction es generalizing R A with
  | nil =>
    simp at ha
    obtain ⟨_,hr,sub⟩ := mem_filter.mp hm
    exact ⟨by rw [indexOf,hc]; exact card_pos.mpr ⟨M,hm⟩,
      Subset.antisymm hr (sub.trans ha)⟩
  | cons e es ih =>
    have total : count R (A.erase e) + count (insert e R) A = count R A := by
      simp only [hc]; exact partition S R A e
    obtain ⟨hs,hr,sub⟩ := mem_filter.mp hm
    by_cases h : e ∈ M
    · have ha' : A ⊆ insert e R ∪ es.toFinset := by
        simp only [subset_iff,mem_insert,mem_union,List.mem_toFinset,List.mem_cons] at ha ⊢
        grind
      obtain ⟨lt,eq⟩ := ih _ _ ha'
        (mem_filter.mpr ⟨hs,insert_subset_iff.mpr ⟨h,hr⟩,sub⟩)
      rw [indexOf,if_pos h]
      exact ⟨by omega,by simp [unrank,eq]⟩
    · have ha' : A.erase e ⊆ R ∪ es.toFinset := by
        simp only [subset_iff,mem_erase,mem_union,List.mem_toFinset,List.mem_cons] at ha ⊢
        grind
      have sub' : M ⊆ A.erase e := by
        intro x hx
        exact mem_erase.mpr ⟨by rintro rfl; exact h hx,sub hx⟩
      obtain ⟨lt,eq⟩ := ih _ _ ha' (mem_filter.mpr ⟨hs,hr,sub'⟩)
      rw [indexOf,if_neg h]
      exact ⟨by omega,by simp [unrank,lt,eq]⟩

theorem indexOf_unrank (hc : ∀ R A, count R A = (fiber S R A).card)
    (es : List E) (R A : Finset E) (ha : A ⊆ R ∪ es.toFinset)
    (i : ℕ) (hi : i < count R A) :
    indexOf count es R A (unrank count es R A i) = i := by
  have m := (cover hc es R A ha (unrank count es R A i)).mpr ⟨i,hi,rfl⟩
  obtain ⟨lt,eq⟩ := indexOf_spec hc es R A ha _ m
  exact (bijection hc es R A ha).2.1 (mem_range.mpr lt) (mem_range.mpr hi) eq

end URMUnrank
#print axioms URMUnrank.indexOf_spec
#print axioms URMUnrank.indexOf_unrank
