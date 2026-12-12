import WordRuns
open scoped BigOperators
set_option linter.style.haveILetI false
namespace LiteralWordRuns
open GlobalGapWords
universe u v
variable {Q : Type u} {Alphabet : Type v}

/-- A Boolean-transition run records its actual next state at every letter. -/
def Run (A : Alphabet → Matrix Q Q ℕ) : List Alphabet → Q → Q → Type u
  | [], s, t => ULift.{u} (PLift (s=t))
  | a::w, s, t => Σ q : Q, PLift (0 < A a s q) × Run A w q t

@[instance_reducible] noncomputable def runFintype [Fintype Q]
    (A : Alphabet → Matrix Q Q ℕ) (w : List Alphabet) (s t : Q) :
    Fintype (Run A w s t) := by
  classical
  induction w generalizing s with
  | nil => unfold Run; infer_instance
  | cons a w ih =>
    letI : (q : Q) → Fintype (Run A w q t) := ih
    unfold Run
    infer_instance

noncomputable def count [Fintype Q] (A : Alphabet → Matrix Q Q ℕ)
    (w : List Alphabet) (s t : Q) : ℕ :=
  @Fintype.card _ (runFintype A w s t)

theorem count_eq_word [Fintype Q] [DecidableEq Q] (A : Alphabet → Matrix Q Q ℕ)
    (hBool : ∀ a s t, A a s t ≤ 1) (w : List Alphabet) (s t : Q) :
    count A w s t = word A w s t := by
  classical
  induction w generalizing s with
  | nil =>
    have hc : count A [] s t = Fintype.card (ULift.{u} (PLift (s=t))) :=
      @Fintype.card_congr _ _ (runFintype A [] s t) _ (Equiv.refl _)
    rw [hc]
    by_cases h : s=t <;> simp [word,h]
  | cons a w ih =>
    letI : (q : Q) → Fintype (Run A w q t) := fun q => runFintype A w q t
    have hc : count A (a::w) s t = Fintype.card (Σ q : Q, PLift (0 < A a s q) × Run A w q t) :=
      @Fintype.card_congr _ _ (runFintype A (a::w) s t) _ (Equiv.refl _)
    rw [hc, Fintype.card_sigma]
    simp only [Fintype.card_prod,word,List.map_cons,List.prod_cons,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro q _
    have hh := ih q
    change _ * count A w q t = A a s q * word A w q t
    rw [hh]
    congr 1
    by_cases h : 0 < A a s q
    · have h1 : A a s q = 1 := by have := hBool a s q; omega
      simp [h1]
    · have h0 : A a s q = 0 := by omega
      simp [h0]

def states (A : Alphabet → Matrix Q Q ℕ) :
    (w : List Alphabet) → (s t : Q) → Run A w s t → Fin (w.length+1) → Q
  | [], s, _, _, _ => s
  | _a::w, s, t, ⟨q,_,p⟩, i => Fin.cases s (states A w q t p) i

@[simp] theorem first (A : Alphabet → Matrix Q Q ℕ) (w : List Alphabet) (s t : Q)
    (p : Run A w s t) : states A w s t p 0 = s := by
  cases w with
  | nil => rfl
  | cons a w => rcases p with ⟨q,h,p⟩; rfl

@[simp] theorem last (A : Alphabet → Matrix Q Q ℕ) (w : List Alphabet) (s t : Q)
    (p : Run A w s t) : states A w s t p (Fin.last w.length) = t := by
  induction w generalizing s with
  | nil => exact p.down.down
  | cons a w ih =>
    rcases p with ⟨q,h,p⟩
    change Fin.cases s (states A w q t p) (Fin.last w.length).succ = t
    simpa only [Fin.cases_succ] using ih q p

theorem adjacent (A : Alphabet → Matrix Q Q ℕ) (w : List Alphabet) (s t : Q)
    (p : Run A w s t) (i : Fin w.length) :
    0 < A (w.get i) (states A w s t p i.castSucc) (states A w s t p i.succ) := by
  induction w generalizing s with
  | nil => exact Fin.elim0 i
  | cons a w ih =>
    rcases p with ⟨q,h,p⟩
    cases i using Fin.cases with
    | zero =>
      change 0 < A a s (states A w q t p 0)
      simpa only [first] using h.down
    | succ i =>
      change 0 < A (w.get i)
        (Fin.cases s (states A w q t p) i.castSucc.succ)
        (Fin.cases s (states A w q t p) i.succ.succ)
      simpa only [Fin.cases_succ] using ih q p i

theorem exists_fin_run [Fintype Q] [DecidableEq Q]
    (A : Alphabet → Matrix Q Q ℕ) (hBool : ∀ a s t, A a s t ≤ 1)
    (w : List Alphabet) (s t : Q) (h : 0 < word A w s t) :
    ∃ r : Fin (w.length+1) → Q, r 0=s ∧ r (Fin.last w.length)=t ∧
      ∀ i : Fin w.length, 0 < A (w.get i) (r i.castSucc) (r i.succ) := by
  classical
  letI := runFintype A w s t
  have hcount := count_eq_word A hBool w s t
  have hc : 0 < Fintype.card (Run A w s t) := by
    change 0 < count A w s t
    rw [hcount]; exact h
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hc
  exact ⟨states A w s t p,first A w s t p,last A w s t p,adjacent A w s t p⟩

def ValidStates (A : Alphabet → Matrix Q Q ℕ) (w : List Alphabet) (s t : Q) :=
  {r : Fin (w.length+1) → Q // r 0=s ∧ r (Fin.last w.length)=t ∧
      ∀ i : Fin w.length, 0 < A (w.get i) (r i.castSucc) (r i.succ)}

noncomputable def stateMap (A : Alphabet → Matrix Q Q ℕ) (w : List Alphabet) (s t : Q)
    (p : Run A w s t) : ValidStates A w s t :=
  ⟨states A w s t p,first A w s t p,last A w s t p,adjacent A w s t p⟩

theorem stateMap_injective (A : Alphabet → Matrix Q Q ℕ)
    (w : List Alphabet) (s t : Q) : Function.Injective (stateMap A w s t) := by
  induction w generalizing s with
  | nil =>
    intro p q _
    rcases p with ⟨⟨p⟩⟩
    rcases q with ⟨⟨q⟩⟩
    rfl
  | cons a w ih =>
    intro p q h
    rcases p with ⟨x,hx,p⟩
    rcases q with ⟨y,hy,q⟩
    have hf := congrArg (fun z : ValidStates A (a::w) s t => z.val) h
    have hxy : x=y := by
      have h1 := congrFun hf (0 : Fin (w.length+1)).succ
      simpa only [stateMap,states,Fin.cases_succ,first] using h1
    subst y
    have hpq : p=q := by
      apply ih x
      apply Subtype.ext
      funext i
      have h2 := congrFun hf i.succ
      simpa only [stateMap,states,Fin.cases_succ] using h2
    subst q
    rcases hx with ⟨hx⟩
    rcases hy with ⟨hy⟩
    rfl

theorem stateMap_surjective (A : Alphabet → Matrix Q Q ℕ)
    (w : List Alphabet) (s t : Q) : Function.Surjective (stateMap A w s t) := by
  induction w generalizing s with
  | nil =>
    rintro ⟨r,h1,h2,_⟩
    have e : s=t := h1.symm.trans h2
    refine ⟨⟨⟨e⟩⟩, Subtype.ext (funext fun i => ?_)⟩
    have hi : i=0 := by apply Fin.ext; change i.val = 0; have h : i.val < 1 := i.isLt; omega
    subst i
    exact h1.symm
  | cons a w ih =>
    rintro ⟨r,h1,h2,h⟩
    let next := r (0 : Fin (w.length+1)).succ
    let tail : Fin (w.length+1) → Q := fun i => r i.succ
    let ht : ValidStates A w next t := ⟨tail,rfl,h2,by
      intro i
      have hi := h i.succ
      exact hi⟩
    obtain ⟨p,hp⟩ := ih next ht
    have edge : 0 < A a s next := by
      have h0 := h (0 : Fin (w.length+1))
      change 0 < A a (r 0) next at h0
      rwa [h1] at h0
    refine ⟨⟨next,⟨edge⟩,p⟩, Subtype.ext (funext fun i => ?_)⟩
    cases i using Fin.cases with
    | zero => exact h1.symm
    | succ i =>
      have he := congrFun (congrArg (fun z : ValidStates A w next t => z.val) hp) i
      simpa only [stateMap,states,Fin.cases_succ,ht,tail] using he

/-- Runs counted by matrix entries are precisely actual state sequences. -/
noncomputable def stateEquiv (A : Alphabet → Matrix Q Q ℕ)
    (w : List Alphabet) (s t : Q) : Run A w s t ≃ ValidStates A w s t :=
  Equiv.ofBijective (stateMap A w s t)
    ⟨stateMap_injective A w s t,stateMap_surjective A w s t⟩

theorem card_validStates [Fintype Q] [DecidableEq Q]
    (A : Alphabet → Matrix Q Q ℕ) (hBool : ∀ a s t, A a s t ≤ 1)
    (w : List Alphabet) (s t : Q) [Fintype (ValidStates A w s t)] :
    Fintype.card (ValidStates A w s t) = word A w s t := by
  letI := runFintype A w s t
  exact (Fintype.card_congr (stateEquiv A w s t)).symm.trans
    (count_eq_word A hBool w s t)

theorem positive_iff_literal [Fintype Q] [DecidableEq Q]
    (A : Alphabet → Matrix Q Q ℕ) (hBool : ∀ a s t, A a s t ≤ 1)
    (w : List Alphabet) (s t : Q) :
    0 < word A w s t ↔ Nonempty (ValidStates A w s t) := by
  rw [← count_eq_word A hBool w s t]
  letI := runFintype A w s t
  change 0 < Fintype.card (Run A w s t) ↔ _
  exact Fintype.card_pos_iff.trans ⟨fun ⟨p⟩ => ⟨stateEquiv A w s t p⟩,
    fun ⟨r⟩ => ⟨(stateEquiv A w s t).symm r⟩⟩

#print axioms card_validStates
#print axioms positive_iff_literal
#print axioms stateEquiv
#print axioms count_eq_word
#print axioms exists_fin_run
end LiteralWordRuns
