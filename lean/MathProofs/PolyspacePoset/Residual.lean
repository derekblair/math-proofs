import MathProofs.PolyspacePoset.Outer

/-! For the second outer bound, eliminate the unmatched vertices one at
a time. A forced vertex has only the inclusion term, of weight 4/3.
Otherwise the omission and inclusion weights are 1 and 1/3. -/

namespace PolyspacePoset

open Finset

variable {α : Type*} [DecidableEq α] [PartialOrder α] [DecidableLT α]
variable {V U P I : Finset α} {M : List (α × α)}

def independent (U : Finset α) := ∀ x ∈ U, ∀ y ∈ U, ¬ x < y

omit [DecidableLT α] in
/-- Match until the remaining vertices are independent. -/
theorem matching_exists (P : Finset α) :
    ∃ V U M, V ∪ U = P ∧ Disjoint V U ∧ independent U ∧
      Matching V M ∧ V.card = 2 * M.length := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases h : independent P
    · exact ⟨∅,P,[],empty_union _,disjoint_empty_left _,h,trivial,rfl⟩
    unfold independent at h
    push Not at h
    obtain ⟨x,hx,y,hy,lt⟩ := h
    have xy := ne_of_lt lt
    have my := mem_erase.mpr ⟨xy.symm,hy⟩
    obtain ⟨V,U,M,e,dis,hu,hm,size⟩ := ih ((P.erase x).erase y)
      (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx))
    have nx : x ∉ V ∪ U := by rw [e]; simp
    have ny : y ∉ V ∪ U := by rw [e]; simp
    simp only [mem_union,not_or] at nx ny
    have no : x ∉ insert y V := by simp [xy,nx.1]
    refine ⟨insert x (insert y V),U,(x,y)::M,?_,?_,hu,?_,?_⟩
    · rw [insert_union,insert_union,e,insert_erase my,insert_erase hx]
    · simp [disjoint_insert_left,nx.2,ny.2,dis]
    · rw [Matching,erase_insert no,erase_insert ny.1]
      exact ⟨mem_insert_self ..,mem_insert_of_mem (mem_insert_self ..),lt,hm⟩
    · rw [card_insert_of_notMem no,card_insert_of_notMem ny.1,List.length_cons]
      omega

/-- Charge each lost complete edge to a distinct maximal endpoint. -/
theorem Matching.lost (hm : Matching V M) (I : Finset α) :
    (keep I M).length ≤ (keep (core I) M).length + (maxima I ∩ V).card := by
  induction M generalizing V with
  | nil => simp [keep]
  | cons p m ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hx,hy,lt,ht⟩ := hm
    let W := (V.erase x).erase y
    have sub : maxima I ∩ W ⊆ maxima I ∩ V := inter_subset_inter
      (Subset.refl _) ((erase_subset _ _).trans (erase_subset _ _))
    have le := card_le_card sub
    have h := ih ht
    have loss (a : x ∈ I ∧ y ∈ I) (b : ¬ (x ∈ core I ∧ y ∈ core I)) :
        (maxima I ∩ W).card < (maxima I ∩ V).card := by
      have nx : x ∉ maxima I := fun e => (mem_filter.mp e).2 y a.2 lt
      have my : y ∈ maxima I := by
        by_contra no
        exact b ⟨mem_sdiff.mpr ⟨a.1,nx⟩,mem_sdiff.mpr ⟨a.2,no⟩⟩
      exact card_lt_card ((ssubset_iff_of_subset sub).mpr
        ⟨y,mem_inter.mpr ⟨my,hy⟩,by simp [W]⟩)
    change (keep I m).length ≤ (keep (core I) m).length + (maxima I ∩ W).card at h
    simp only [keep,List.filter_cons,decide_eq_true_eq] at h ⊢
    split_ifs with a b b <;> try simp only [List.length_cons]
    · omega
    · have := loss a b
      omega
    · omega
    · omega

def forced (x : α) (I : Finset α) := ∃ y ∈ I, x < y

instance (x : α) (I : Finset α) : Decidable (forced x I) := by
  unfold forced
  infer_instance

def respects (U I : Finset α) := ∀ x ∈ U, forced x I → x ∈ I

instance (U I : Finset α) : Decidable (respects U I) := by
  unfold respects
  infer_instance

def mass (U : Finset α) (M : List (α × α)) (I : Finset α) : ℚ :=
  if respects U I then
    (4/3 : ℚ)^I.card * weight false I M * (1/4 : ℚ)^(maxima I ∩ U).card else 0

theorem mass_nonneg (U : Finset α) (M : List (α × α)) (I : Finset α) :
    0 ≤ mass U M I := by
  unfold mass
  split
  · exact mul_nonneg (mul_nonneg (by positivity) (weight_nonneg ..)) (by positivity)
  · exact le_rfl

private theorem eliminate (hm : Matching V M) {x : α} (hx : x ∉ V) (hu : x ∉ U)
    (hi : independent (insert x U)) (no : x ∉ I) :
    mass (insert x U) M I + mass (insert x U) M (insert x I) = 4/3 * mass U M I := by
  have cmp (z) (hz : z ∈ U) : ¬ z < x :=
    hi z (mem_insert_of_mem hz) x (mem_insert_self ..)
  have ne (z) (hz : z ∈ U) : z ≠ x := fun e => hu (e ▸ hz)
  have win : weight false (insert x I) M = weight false I M :=
    hm.weight_eq _ fun z hz => by simp [show z ≠ x from fun e => hx (e ▸ hz)]
  have un : maxima I ∩ insert x U = maxima I ∩ U := by
    ext z
    by_cases e : z = x
    · subst z; simp [maxima,no]
    · simp [e]
  have eq : maxima (insert x I) ∩ U = maxima I ∩ U := by
    ext z
    by_cases hz : z ∈ U
    · simp [maxima,hz,ne z hz,cmp z hz]
    · simp [hz]
  have a : respects (insert x U) I ↔ ¬ forced x I ∧ respects U I := by
    simp [respects,no]
  have b : respects (insert x U) (insert x I) ↔ respects U I := by
    simp only [respects,forall_mem_insert,mem_insert_self,implies_true,true_and]
    apply forall_congr'
    intro z
    apply forall_congr'
    intro hz
    simp [forced,cmp z hz,ne z hz]
  have mx : x ∈ maxima (insert x I) ↔ ¬ forced x I := by simp [maxima,forced]
  unfold mass
  rw [un,win,card_insert_of_notMem no]
  by_cases f : forced x I
  · have e : maxima (insert x I) ∩ insert x U = maxima I ∩ U := by
      rw [← eq]
      ext z
      by_cases h : z = x
      · subst z; simp [mx,f]
      · simp [h]
    rw [e]
    by_cases r : respects U I <;> simp [a,b,f,r,pow_succ]
    ring
  · have e : maxima (insert x I) ∩ insert x U = insert x (maxima I ∩ U) := by
      rw [← eq]
      ext z
      by_cases h : z = x
      · subst z; simp [mx,f]
      · simp [h]
    rw [e,card_insert_of_notMem (by simp [hu])]
    by_cases r : respects U I <;> simp [a,b,f,r,pow_succ]
    ring

theorem unmatched_sum (hm : Matching V M) (hu : independent U) (dis : Disjoint V U) :
    (∑ I ∈ (V ∪ U).powerset, mass U M I) =
      (4/3 : ℚ)^U.card * ∑ I ∈ V.powerset, (4/3 : ℚ)^I.card * weight false I M := by
  induction U using Finset.induction_on with
  | empty => simp [mass,respects]
  | @insert x U hx ih =>
    obtain ⟨no,du⟩ := disjoint_insert_right.mp dis
    have nx : x ∉ V ∪ U := by simp [no,hx]
    have ind : independent U := fun y hy z hz =>
      hu y (mem_insert_of_mem hy) z (mem_insert_of_mem hz)
    rw [union_insert,sum_powerset_insert nx,← sum_add_distrib,card_insert_of_notMem hx,
      pow_succ',mul_assoc,← ih ind du,mul_sum]
    exact sum_congr rfl fun I h => eliminate hm no hx hu (notMem_mono (mem_powerset.mp h) nx)

end PolyspacePoset
