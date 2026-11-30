import Mathlib

namespace NormalCapacity

private theorem zip_zeros (c : List ℕ) :
    List.zipWith (·+·) (List.replicate c.length (0:ℕ)) c=c := by
  induction c with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ,ih]

/-- Allocate r tokens across capacities, leaving complementary
integer slack. This does not require any divisibility hypotheses. -/
theorem split (c : List ℕ) (r : ℕ) (h : r ≤ c.sum) :
    ∃ used spare : List ℕ,
      used.length=c.length ∧ spare.length=c.length ∧
      List.zipWith (·+·) used spare=c ∧ used.sum=r ∧ spare.sum=c.sum-r := by
  induction c generalizing r with
  | nil =>
      simp at h
      subst r
      exact ⟨[],[],rfl,rfl,rfl,rfl,rfl⟩
  | cons a c ih =>
      by_cases hrs : r≤a
      · refine ⟨r :: List.replicate c.length 0, (a-r)::c, ?_, ?_, ?_, ?_, ?_⟩
        · simp
        · simp
        · simp only [List.zipWith_cons_cons, zip_zeros]
          congr 1
          omega
        · simp
        · simp only [List.sum_cons]
          omega
      · have htail : r-a≤c.sum := by
          simp only [List.sum_cons] at h
          omega
        obtain ⟨u,v,hlen,hv,hcover,hs,ht⟩ := ih (r-a) htail
        refine ⟨a::u,0::v, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hlen]
        · simp [hv]
        · simp [hcover]
        · simp only [List.sum_cons,hs]
          omega
        · simp only [List.sum_cons,zero_add,ht]
          omega

/-- Each component chooses an arbitrary composition of its degree,
and any unused capacity becomes coordinate slack. -/
inductive Allocation : List ℕ → List ℕ → List (List ℕ) → List ℕ → Prop
  | nil (c : List ℕ) : Allocation [] c [] c
  | cons {d : ℕ} {ds c used spare : List ℕ} {rows : List (List ℕ)} {final : List ℕ}
      (hu : used.length=c.length) (hs : spare.length=c.length)
      (hc : List.zipWith (·+·) used spare=c) (hd : used.sum=d)
      (rest : Allocation ds spare rows final) :
      Allocation (d::ds) c (used::rows) final

theorem allocate (d c : List ℕ) (h : d.sum≤c.sum) :
    ∃ rows final, Allocation d c rows final := by
  induction d generalizing c with
  | nil => exact ⟨[],c,.nil c⟩
  | cons r ds ih =>
      have hr : r≤c.sum := by simpa [List.sum_cons] using (show r≤r+ds.sum by omega).trans h
      obtain ⟨u,v,hu,hv,hc,hd,hs⟩ := split c r hr
      have hh : ds.sum≤v.sum := by
        simp only [List.sum_cons] at h
        omega
      obtain ⟨rows,final,other⟩ := ih v hh
      exact ⟨u::rows,final,.cons hu hv hc hd other⟩

#print axioms split
#print axioms allocate
end NormalCapacity
