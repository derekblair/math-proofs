import BufferedGrowth

namespace ProductiveTrim
open GlobalGapWords GlobalGapMatrix LiteralRunCrossings BufferedGrowth
open scoped BigOperators Matrix
open Matrix
variable {A Q : Type*} [Fintype Q] [DecidableEq Q]

abbrev R (δ : A → Matrix Q Q ℕ) := Relation.ReflTransGen (anyLabel δ)

def productive (δ : A → Matrix Q Q ℕ) (I F : Finset Q) (p : Q) : Prop :=
  (∃ s∈I,R δ s p) ∧ ∃ t∈F,R δ p t

abbrev Core (δ : A → Matrix Q Q ℕ) (I F : Finset Q) := {p : Q // productive δ I F p}

noncomputable instance coreDecidable (δ : A → Matrix Q Q ℕ) (I F : Finset Q) :
    DecidablePred (productive δ I F) := Classical.decPred _

noncomputable instance coreFinite (δ : A → Matrix Q Q ℕ) (I F : Finset Q) :
    Fintype (Core δ I F) :=
  inferInstanceAs (Fintype {p : Q // productive δ I F p})

def trim (δ : A → Matrix Q Q ℕ) (I F : Finset Q) (a : A) :
    Matrix (Core δ I F) (Core δ I F) ℕ :=
  fun p q => δ a p.val q.val

noncomputable def liftSet {δ : A → Matrix Q Q ℕ} {I F : Finset Q} (S : Finset Q) :
    Finset (Core δ I F) := S.subtype (productive δ I F)

theorem positive_reaches (δ : A → Matrix Q Q ℕ) (w : List A) (s t : Q)
    (h : 0 < word δ w s t) : R δ s t := by
  induction w generalizing s with
  | nil =>
    have e : s=t := by
      by_contra hn
      simp [word,hn] at h
    subst t
    exact Relation.ReflTransGen.refl
  | cons a w ih =>
    change 0 < (δ a * word δ w) s t at h
    obtain ⟨p,hp,hq⟩ := (support_multiplication _ _ _ _).mp h
    exact (Relation.ReflTransGen.single (⟨a,hp⟩ : anyLabel δ s p)).trans (ih p hq)

omit [Fintype Q] [DecidableEq Q] in
theorem productive_between (δ : A → Matrix Q Q ℕ) (I F : Finset Q) (s p t : Q)
    (hs : ∃ x∈I,R δ x s) (ht : ∃ y∈F,R δ t y)
    (h₁ : R δ s p) (h₂ : R δ p t) : productive δ I F p := by
  obtain ⟨x,hx,hp⟩ := hs
  obtain ⟨y,hy,hq⟩ := ht
  exact ⟨⟨x,hx,hp.trans h₁⟩,⟨y,hy,h₂.trans hq⟩⟩

theorem word_trim_eq (δ : A → Matrix Q Q ℕ) (I F : Finset Q)
    (w : List A) (s t : Core δ I F) :
    word (trim δ I F) w s t = word δ w s.val t.val := by
  classical
  induction w generalizing s with
  | nil =>
    by_cases h : s.val=t.val
    · have e : s=t := Subtype.ext h
      subst t
      simp [word]
    · have h' : s≠t := fun e=> h (congrArg Subtype.val e)
      simp [word,h,h']
  | cons a w ih =>
    change ((trim δ I F a) * word (trim δ I F) w) s t =
      (δ a * word δ w) s.val t.val
    rw [Matrix.mul_apply,Matrix.mul_apply]
    simp only [trim,ih]
    let term := fun p : Q => δ a s.val p * word δ w p t.val
    have hn : ∀ p, ¬productive δ I F p → term p=0 := by
      intro p hp
      by_contra hz
      change δ a s.val p * word δ w p t.val ≠ 0 at hz
      obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hz
      exact hp (productive_between δ I F _ _ _ s.property.1 t.property.2
        (Relation.ReflTransGen.single ⟨a,Nat.pos_of_ne_zero h₁⟩) (positive_reaches δ w _ _ (Nat.pos_of_ne_zero h₂)))
    calc
      (∑ p : Core δ I F, term p.val) =
          ∑ p ∈ (Finset.univ : Finset Q).filter (productive δ I F), term p := by
        symm
        apply Finset.sum_subtype
        simp
      _ = ∑ p : Q, term p := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : productive δ I F p <;> simp [hp,hn]

omit [Fintype Q] [DecidableEq Q] in
theorem bool_trim (δ : A → Matrix Q Q ℕ) (I F : Finset Q)
    (h : ∀ a p q, δ a p q ≤ 1) :
    ∀ a p q, trim δ I F a p q ≤ 1 := fun a p q=>h a p.val q.val

omit [Fintype Q] [DecidableEq Q] in
theorem lifted_sum {δ : A → Matrix Q Q ℕ} {I F : Finset Q}
    (S : Finset Q) (f : Q → ℕ) :
    (∑ p ∈ (liftSet S : Finset (Core δ I F)), f p.val) =
      ∑ p ∈ S.filter (productive δ I F), f p := by
  unfold liftSet
  rw [← Finset.subtype_map (productive δ I F),Finset.sum_map]
  rfl

theorem score_trim_eq (δ : A → Matrix Q Q ℕ) (I F : Finset Q) (w : List A) :
    score (trim δ I F) (liftSet I) (liftSet F) w = score δ I F w := by
  classical
  simp only [score,word_trim_eq]
  have hInner (s : Core δ I F) :
      (∑ t ∈ (liftSet F : Finset (Core δ I F)), word δ w s.val t.val) =
      ∑ t ∈ F.filter (productive δ I F), word δ w s.val t :=
    lifted_sum F (fun t => word δ w s.val t)
  simp only [hInner]
  rw [lifted_sum (δ:=δ) (I:=I) (F:=F) I (fun s => ∑ t ∈ F.filter (productive δ I F), word δ w s t)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases hp : productive δ I F s
  · simp only [hp,ite_true,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases hq : productive δ I F t
    · simp [hq]
    · have hz : word δ w s t=0 := by
        by_contra h
        exact hq ⟨⟨s,hs,positive_reaches δ w s t (Nat.pos_of_ne_zero h)⟩,
          ⟨t,ht,Relation.ReflTransGen.refl⟩⟩
      simp [hq,hz]
  · simp only [hp,ite_false]
    symm
    apply Finset.sum_eq_zero
    intro t ht
    by_contra h
    exact hp ⟨⟨s,hs,Relation.ReflTransGen.refl⟩,
      ⟨t,ht,positive_reaches δ w s t (Nat.pos_of_ne_zero h)⟩⟩

theorem core_access (δ : A → Matrix Q Q ℕ) (I F : Finset Q) (p : Core δ I F) :
    ∃ s ∈ (liftSet I : Finset (Core δ I F)), ∃ u, 0 < word (trim δ I F) u s p := by
  obtain ⟨s,hs,hsp⟩ := p.property.1
  have hp : productive δ I F s :=
    productive_between δ I F s s p ⟨s,hs,Relation.ReflTransGen.refl⟩ p.property.2
      Relation.ReflTransGen.refl hsp
  obtain ⟨u,hu⟩ := return_word δ s p.val hsp
  exact ⟨⟨s,hp⟩,by simpa [liftSet] using hs,u,by rwa [word_trim_eq]⟩

theorem core_exit (δ : A → Matrix Q Q ℕ) (I F : Finset Q) (p : Core δ I F) :
    ∃ t ∈ (liftSet F : Finset (Core δ I F)), ∃ u, 0 < word (trim δ I F) u p t := by
  obtain ⟨t,ht,hpt⟩ := p.property.2
  have hp : productive δ I F t :=
    productive_between δ I F p t t p.property.1 ⟨t,ht,Relation.ReflTransGen.refl⟩
      hpt Relation.ReflTransGen.refl
  obtain ⟨u,hu⟩ := return_word δ p.val t hpt
  exact ⟨⟨t,hp⟩,by simpa [liftSet] using ht,u,by rwa [word_trim_eq]⟩

#print axioms score_trim_eq
#print axioms core_access
#print axioms core_exit
#print axioms word_trim_eq
end ProductiveTrim
