import Mathlib

namespace URMUnrank
open Finset
variable {E : Type*} [DecidableEq E]

/-- S is fixed throughout, e.g. the family attaining the original optimum. -/
def fiber (S : Finset (Finset E)) (R A : Finset E) :=
  S.filter fun M => R ⊆ M ∧ M ⊆ A

def unrank (count : Finset E → Finset E → ℕ) :
    List E → Finset E → Finset E → ℕ → Finset E
  | [], R, _, _ => R
  | e :: es, R, A, i =>
    let n := count R (A.erase e)
    if i < n then unrank count es R (A.erase e) i
    else unrank count es (insert e R) A (i - n)

theorem partition (S : Finset (Finset E)) (R A : Finset E) (e : E) :
    (fiber S R (A.erase e)).card + (fiber S (insert e R) A).card =
      (fiber S R A).card := by
  have h₀ : fiber S R (A.erase e) = (fiber S R A).filter (fun M => e ∉ M) := by
    ext M
    simp only [fiber,mem_filter,subset_iff,mem_erase]
    grind
  have h₁ : fiber S (insert e R) A = (fiber S R A).filter (fun M => e ∈ M) := by
    ext M
    simp only [fiber,mem_filter,insert_subset_iff]
    tauto
  rw [h₀,h₁,add_comm]
  exact card_filter_add_card_filter_not _

variable {S : Finset (Finset E)} {count : Finset E → Finset E → ℕ}

theorem cover (hc : ∀ R A, count R A = (fiber S R A).card)
    (es : List E) (R A : Finset E) (ha : A ⊆ R ∪ es.toFinset)
    (M : Finset E) : M ∈ fiber S R A ↔ ∃ i < count R A, unrank count es R A i = M := by
  induction es generalizing R A with
  | nil =>
    simp at ha
    have eq : ∀ N ∈ fiber S R A, R = N := by
      intro N hn
      obtain ⟨_,hr,hn⟩ := mem_filter.mp hn
      exact Subset.antisymm hr (hn.trans ha)
    constructor
    · intro h
      exact ⟨0,by rw [hc]; exact card_pos.mpr ⟨M,h⟩,eq M h⟩
    · rintro ⟨i,hi,rfl⟩
      rw [hc] at hi
      obtain ⟨N,hn⟩ := card_pos.mp (Nat.zero_lt_of_lt hi)
      simpa only [unrank,eq N hn] using hn
  | cons e es ih =>
    have h₀ : A.erase e ⊆ R ∪ es.toFinset := by
      simp only [subset_iff,mem_erase,mem_union,List.mem_toFinset,List.mem_cons] at *
      grind
    have h₁ : A ⊆ insert e R ∪ es.toFinset := by
      simp only [subset_iff,mem_insert,mem_union,List.mem_toFinset,List.mem_cons] at *
      grind
    have total : count R (A.erase e) + count (insert e R) A = count R A := by
      simp only [hc]; exact partition S R A e
    have branches : M ∈ fiber S R A ↔
        M ∈ fiber S R (A.erase e) ∨ M ∈ fiber S (insert e R) A := by
      simp only [fiber,mem_filter,subset_iff,mem_insert,mem_erase]
      grind
    rw [branches,ih _ _ h₀,ih _ _ h₁]
    constructor
    · rintro (⟨i,hi,eq⟩|⟨i,hi,eq⟩)
      · exact ⟨i,by omega,by simp [unrank,hi,eq]⟩
      · refine ⟨count R (A.erase e) + i,by omega,?_⟩
        simp [unrank,eq]
    · rintro ⟨i,hi,eq⟩
      by_cases h : i < count R (A.erase e)
      · exact .inl ⟨i,h,by simpa [unrank,h] using eq⟩
      · exact .inr ⟨i - count R (A.erase e),by omega,by simpa [unrank,h] using eq⟩

/-- Hence a uniform valid index gives exactly one preimage per solution. -/
theorem bijection (hc : ∀ R A, count R A = (fiber S R A).card)
    (es : List E) (R A : Finset E) (ha : A ⊆ R ∪ es.toFinset) :
    Set.BijOn (unrank count es R A) ↑(range (count R A)) ↑(fiber S R A) := by
  have img : (range (count R A)).image (unrank count es R A) = fiber S R A := by
    ext M
    simp only [mem_image,mem_range,cover hc es R A ha M]
  have inj := card_image_iff.mp (show ((range (count R A)).image
    (unrank count es R A)).card = (range (count R A)).card by rw [img,card_range,hc])
  rw [← img,coe_image]
  exact ⟨Set.mapsTo_image _ _,inj,Set.surjOn_image _ _⟩

end URMUnrank
#print axioms URMUnrank.partition
#print axioms URMUnrank.cover
#print axioms URMUnrank.bijection
