import MathProofs.ATSPCore.Witness

/-! Independent physical assignments and covers concatenate to a
permutation. Acyclicity prevents unmarked cycles in the assignment. -/
noncomputable section
namespace ATSPCore
open Finset Equiv
open scoped Classical
variable {V I : Type} [Fintype V] {P : Parts V} {N : Network V I}
  {m : V → Option I} {σ : Perm V} {f g : V → V} {B : Finset (V × V)}

theorem join_bijections (a : Bij f P.R P.U) (b : Bij g P.rows P.letters) :
    ∃ σ : Perm V, (∀ x ∈ P.R, σ x = f x) ∧ (∀ x ∈ P.rows, σ x = g x) := by
  let F := fun x => if x ∈ P.R then f x else g x
  have left (x : V) (hx : x ∈ P.R) : F x = f x := ite_eq_left hx
  have right (x : V) (hx : x ∈ P.rows) : F x = g x := ite_eq_right (mem_rows.mp hx)
  have col (x : V) : F x ∈ P.U ↔ x ∈ P.R := by
    by_cases h : x ∈ P.R
    · rw [left x h]
      exact iff_of_true (a.into _ h) h
    have k := mem_rows.mpr h
    rw [right x k]
    exact iff_of_false (mem_letters.mp (b.into x k)) h
  have bij : Function.Bijective F := by
    constructor
    · intro x y he
      have iff : x ∈ P.R ↔ y ∈ P.R := by rw [← col,← col,he]
      by_cases hx : x ∈ P.R
      · have hy := iff.mp hx
        rw [left x hx,left y hy] at he
        exact a.inj x hx y hy he
      have h₁ := mem_rows.mpr hx
      have h₂ := mem_rows.mpr (mt iff.mpr hx)
      rw [right x h₁,right y h₂] at he
      exact b.inj x h₁ y h₂ he
    intro y
    by_cases hy : y ∈ P.U
    · obtain ⟨x,hx,e⟩ := a.onto _ hy
      exact ⟨x,(left x hx).trans e⟩
    obtain ⟨x,hx,e⟩ := b.onto _ (mem_letters.mpr hy)
    exact ⟨x,(right x hx).trans e⟩
  exact ⟨Equiv.ofBijective F bij,left,right⟩

omit [Fintype V] in
lemma Matching.replace (h : Matching N P m f) (eq : ∀ x ∈ P.R, σ x = f x) :
    Matching N P m σ := by
  refine ⟨⟨?_,?_,?_⟩,?_,h.marks,?_⟩
  · intro x hx
    rw [eq _ hx]
    exact h.bij.into _ hx
  · exact fun _ _ _ _ e => σ.injective e
  · intro y hy
    obtain ⟨x,hx,e⟩ := h.bij.onto _ hy
    exact ⟨x,hx,(eq _ hx).trans e⟩
  · intro x hx
    rw [eq _ hx]
    exact h.valid _ hx
  · intro x hx hm
    rw [eq _ hx]
    exact h.chain _ hx hm

/-- Being downstream of a mark is forward closed and hence invariant. -/
lemma origin_stable (m : V → Option I) (σ : Perm V) (x : V) :
    (∃ i, Origin m σ (σ x) i) ↔ ∃ i, Origin m σ x i := by
  let T := univ.filter (fun y => ∃ i, Origin m σ y i)
  have mem (y : V) : y ∈ T ↔ ∃ i, Origin m σ y i := by simp [T]
  have eq : T.image σ = T := by
    apply eq_of_subset_of_card_le _ (card_image_of_injective _ σ.injective).ge
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨i,h⟩ := (mem _).mp hv
    apply (mem _).mpr
    cases he : m (σ v) with
    | none => exact ⟨i,h.next he⟩
    | some j => exact ⟨j,.here he⟩
  rw [← mem,← mem]
  nth_rw 1 [← eq]
  simp only [mem_image,σ.injective.eq_iff,exists_eq_right]

variable {S : Finset V} {E : V → V → Prop} {D w : V → V → ℤ} {L : ℕ}

theorem matching_covered (shape : P.Shape S L) (hd : starts E S (L+1) = ∅)
    (h : Matching (N.overlay w S E D) P m σ)
    (root : ∀ x ∈ P.rows, ∃ e ∈ P.exits, Route P.rows σ e x) :
    Covered m σ := by
  let good (u : V) := ∃ i, Origin m σ u i
  have unmarked (u : V) (bad : ¬good u) : m u = none := by
    cases he : m u with
    | none => rfl
    | some i => exact (bad ⟨i,.here he⟩).elim
  have walk (k : ℕ) (u : V) (hr : u ∈ P.R) (hs : u ∈ S) (bad : ¬good u) :
      u ∈ starts E S k := by
    induction k generalizing u with
    | zero => exact hs
    | succ k ih =>
      have hm := unmarked _ bad
      have ht := shape.columns (h.bij.into _ hr)
      have hv := h.valid u hr
      rw [hm,Network.allowed] at hv
      exact mem_filter.mpr ⟨hs,σ u,ih _ (h.chain _ hr hm) ht (mt (origin_stable m σ u).mp bad),
        (hv.resolve_left (not_not.mpr hs)).resolve_left (not_not.mpr ht)⟩
  have inside (u : V) (hr : u ∈ P.R) : good u := by
    by_contra bad
    have := walk (L+1) (σ u) (h.chain _ hr (unmarked _ bad)) (shape.columns (h.bij.into _ hr))
      (mt (origin_stable m σ u).mp bad)
    simp [hd] at this
  intro v
  by_cases hr : v ∈ P.R
  · exact inside v hr
  obtain ⟨e,he,p⟩ := root v (mem_rows.mpr hr)
  obtain ⟨u,hu,eu⟩ := h.bij.onto _ (mem_sdiff.mp he).1
  have init : good e := eu ▸ (origin_stable m σ _).mpr (inside _ hu)
  clear hr
  induction p with
  | nil => exact init
  | step _ _ ih => exact (origin_stable m σ _).mpr ih

def matchCost (N : Network V I) (P : Parts V) (m : V → Option I) (f : V → V) :=
  ∑ x ∈ P.R, N.charge x (f x) (m x)

def coverCost (N : Network V I) (P : Parts V) (g : V → V) :=
  ∑ x ∈ P.rows, N.price x (g x)

lemma joined_cost (h : Matching N P m f) (a : ∀ x ∈ P.R, σ x = f x)
    (b : ∀ x ∈ P.rows, σ x = g x) :
    N.total m σ = matchCost N P m f + coverCost N P g := by
  unfold Network.total matchCost coverCost
  rw [← sum_add_sum_compl P.R]
  congr 1
  · exact sum_congr rfl (fun x hx => by rw [a _ hx])
  apply sum_congr rfl
  intro x hx
  rw [b x hx,h.marks _ (mem_rows.mp hx),Network.charge]

end ATSPCore
