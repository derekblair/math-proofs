import MathProofs.HasseJump.ExpressionCoreTrace

/-! # Output bound for terminal completions

At each level the distinct live masks are projections of the final
answers. An overflow therefore witnesses more than b answers, even
if the scan stopped storing masks before reaching the final level.
-/

namespace HasseJump.Clique.Search.Cores.Traces
open HasseTreedepth Param Finset
open Cuts.Numeric (Masks code code_length takeOut)

variable {p : Poset} {j b : ℕ} {T W U : Finset (Fin p.code.N)} {L : Masks}

theorem Exact.count (h : Exact p j T W U L) :
    L.length ≤ (sides p j T W).card := by
  rw [← List.toFinset_card_of_nodup h.1]
  apply card_le_card_of_surjOn (fun A => code (U ∩ A))
  intro w hw
  obtain ⟨A,m,rfl⟩ := (h.2 w).mp (List.mem_toFinset.mp hw)
  exact ⟨A,m,rfl⟩

theorem Exact.full (h : Exact p j T W univ L) :
    L.toFinset = (sides p j T W).image code := by
  ext w
  simp only [List.mem_toFinset,h.2,univ_inter,mem_image,eq_comm]

theorem Exact.length (h : Exact p j T W univ L) :
    L.length = (sides p j T W).card := by
  rw [← List.toFinset_card_of_nodup h.1,h.full,card_image_of_injective _ Cuts.Numeric.faithful]

private theorem walk (sub : T ⊆ U) (h : Exact p j T W U L)
    (xs : List (Fin p.code.N)) (nd : xs.Nodup)
    (free : ∀ x, x ∈ xs ↔ x ∉ U) (init : L.length ≤ b) :
    let R := ((xs.map Fin.val).foldl (step p j b) (code U,L)).2
    (Exact p j T W univ R ∧ R.length ≤ b) ∨
      (R = [] ∧ b < (sides p j T W).card) := by
  induction xs generalizing U L with
  | nil =>
    have e : U = univ := eq_univ_of_forall fun x => by
      by_contra a
      exact List.not_mem_nil ((free x).mpr a)
    subst U
    exact .inl ⟨h,init⟩
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have out := (free x).mp List.mem_cons_self
    have more := advance_exact sub out h
    have tailFree (y) : y ∈ xs ↔ y ∉ insert x U := by
      rw [mem_insert,not_or,← free,List.mem_cons]
      by_cases same : y = x
      · subst y
        simp [fresh]
      simp [same]
    simp only [List.map_cons,List.foldl_cons,step]
    cases size : decide ((branch p j (code U,L) x.val).length ≤ b) with
    | true =>
      rw [Bool.cond_true,add_eq]
      exact ih (sub.trans (subset_insert _ _)) more tail tailFree (of_decide_eq_true size)
    | false =>
      refine .inr ⟨?_,lt_of_lt_of_le (Nat.lt_of_not_ge (of_decide_eq_false size)) more.count⟩
      have stop (ys t : List ℕ) :
          (ys.foldl (step p j b) (t,[])).2 = [] := by
        induction ys generalizing t with
        | nil => rfl
        | cons v vs rest =>
          rw [List.foldl_cons]
          simpa [step,branch] using rest (add p.code.N t v)
      exact stop _ _

theorem complete (sub : W ⊆ T) (pos : 0 < b) :
    let R := enumerate p j b (code T,code W)
    (Exact p j T W univ R ∧ R.length ≤ b) ∨
      (R = [] ∧ b < (sides p j T W).card) := by
  have start := initial (j := j) sub
  have len : (seed p j (code T,code W)).2.length ≤ b :=
    (List.length_filter_le _ _).trans pos
  let xs := Frontier.Exact.row (univ \ T)
  have nd : xs.Nodup := (List.nodup_finRange _).filter _
  have free (x) : x ∈ xs ↔ x ∉ T := by
    rw [← List.mem_toFinset,Frontier.Exact.row_set]
    simp
  simp only [enumerate,← Cuts.Numeric.full p.code.N,
    (Cuts.Numeric.select _ (subset_univ T)).2]
  exact walk (Subset.refl T) start xs nd free len

theorem enumerate_iff {A : Finset (Fin p.code.N)} (sub : W ⊆ T) (pos : 0 < b) :
    code A ∈ enumerate p j b (code T,code W) ↔
      A ∈ sides p j T W ∧ (sides p j T W).card ≤ b := by
  rcases complete (j := j) sub pos with ⟨ok,le⟩ | ⟨empty,big⟩
  · rw [ok.length] at le
    rw [← List.mem_toFinset,ok.full,mem_image,and_iff_left le]
    exact ⟨fun ⟨_,m,e⟩ => Cuts.Numeric.faithful e ▸ m,fun m => ⟨_,m,rfl⟩⟩
  · simp [empty,big.not_ge]

end HasseJump.Clique.Search.Cores.Traces
