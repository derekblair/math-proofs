import Mathproofs.MatrixExponent.Network

/-! The actual controlled word-swap network and its exact indicator semantics. -/

noncomputable section

namespace Mathproofs.MatrixExponent.Network

open scoped BigOperators

universe r

variable {R : Type r}

/-- The flag coordinates name direction (false input, true output) and the lane. -/
abbrev SwapLane := Bool × Bool

abbrev swapExtendArity (X : Type) : Unit ⊕ Bool → Type
  | .inl _ => X ⊕ Unit
  | .inr false => Fin 3
  | .inr true => Fin 5

instance (X : Type) [Fintype X] (p : Unit ⊕ Bool) : Fintype (swapExtendArity X p) := by
  rcases p with _ | b
  · unfold swapExtendArity
    infer_instance
  · cases b <;> unfold swapExtendArity <;> infer_instance

def swapExtendParts {X : Type} (H : Network.{r,0,0,0} R (X ⊕ Unit))
    [CommSemiring R] (p : Unit ⊕ Bool) : Network.{r,0,0,0} R (swapExtendArity X p) :=
  match p with
  | .inl _ => H
  | .inr false => splitter (R := R)
  | .inr true => bitSwap (R := R)

def swapExtendLayout (X : Type) :
    (Σ p : Unit ⊕ Bool, swapExtendArity X p) ≃ ((SwapLane ⊕ X) ⊕ Unit) ⊕ (Bool × Bool) where
  toFun
    | ⟨.inl _, .inl x⟩ => .inl (.inl (.inr x))
    | ⟨.inl _, .inr _⟩ => .inr (true,true)
    | ⟨.inr false, i⟩ => ![Sum.inl (Sum.inr ()), Sum.inr (false,false), Sum.inr (true,false)] i
    | ⟨.inr true, i⟩ => ![Sum.inr (false,true), Sum.inl (Sum.inl (Sum.inl (false,false))),
        Sum.inl (Sum.inl (Sum.inl (false,true))), Sum.inl (Sum.inl (Sum.inl (true,false))),
        Sum.inl (Sum.inl (Sum.inl (true,true)))] i
  invFun
    | .inl (.inl (.inr x)) => ⟨.inl (), .inl x⟩
    | .inl (.inr _) => ⟨.inr false, 0⟩
    | .inl (.inl (.inl (false,false))) => ⟨.inr true, 1⟩
    | .inl (.inl (.inl (false,true))) => ⟨.inr true, 2⟩
    | .inl (.inl (.inl (true,false))) => ⟨.inr true, 3⟩
    | .inl (.inl (.inl (true,true))) => ⟨.inr true, 4⟩
    | .inr (false,false) => ⟨.inr false, 1⟩
    | .inr (false,true) => ⟨.inr true, 0⟩
    | .inr (true,false) => ⟨.inr false, 2⟩
    | .inr (true,true) => ⟨.inl (), .inr ()⟩
  left_inv := by
    rintro ⟨p,i⟩
    rcases p with t | b
    · cases t
      rcases i with x | t
      · rfl
      · cases t; rfl
    · cases b
      · change Fin 3 at i
        fin_cases i <;> rfl
      · change Fin 5 at i
        fin_cases i <;> rfl
  right_inv := by
    rintro (p | ⟨b,c⟩)
    · rcases p with (⟨a,b⟩ | x) | t
      · cases a <;> cases b <;> rfl
      · rfl
      · cases t; rfl
    · cases b <;> cases c <;> rfl

def swapExtend {X : Type} [Fintype X] [CommSemiring R]
    (H : Network.{r,0,0,0} R (X ⊕ Unit)) : Network.{r,0,0,0} R ((SwapLane ⊕ X) ⊕ Unit) :=
  (parallel (swapExtendParts H)).glue (swapExtendLayout X)

def swapTail {X : Type} (u : (SwapLane ⊕ X) ⊕ Unit → Bool) (q : Bool) : X ⊕ Unit → Bool
  | .inl x => u (.inl (.inr x))
  | .inr _ => q

def swapHead {X : Type} (u : (SwapLane ⊕ X) ⊕ Unit → Bool) (q : Bool) : Prop :=
  u (.inl (.inl (true,false))) = u (.inl (.inl (false,q))) ∧
  u (.inl (.inl (true,true))) = u (.inl (.inl (false,!q)))

instance {X : Type} (u : (SwapLane ⊕ X) ⊕ Unit → Bool) (q : Bool) : Decidable (swapHead u q) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem eval_swapExtend {X : Type} [Fintype X] [CommSemiring R]
    (H : Network.{r,0,0,0} R (X ⊕ Unit)) (u : (SwapLane ⊕ X) ⊕ Unit → Bool) :
    (swapExtend H).eval u = H.eval (swapTail u (u (.inr ()))) *
      (if swapHead u (u (.inr ())) then 1 else 0) := by
  classical
  let s := u (.inr ())
  let g (b : Bool → Bool) : R :=
    H.eval (swapTail u (b true)) *
      ((if swapHead u (b false) then 1 else 0) *
       (if b false = s ∧ b true = s then 1 else 0))
  unfold swapExtend
  rw [eval_glue]
  simp only [eval_parallel]
  trans ∑ b : Bool → Bool, g b
  · refine Finset.sum_equiv (Equiv.refl (Bool → Bool)) (by simp) ?_
    intro b _
    rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_bool]
    change H.eval _ * ((bitSwap (R := R)).eval _ * (splitter (R := R)).eval _) = g b
    rw [eval_bitSwap, eval_splitter]
    have h : (fun p : X ⊕ Unit => gluedExterior (swapExtendLayout X) u b ⟨.inl (),p⟩) =
        swapTail u (b true) := by
      funext p
      rcases p with x | t
      · rfl
      · cases t; rfl
    rw [h]
    cases hb : b false <;> simp [g, swapHead, hb, s, gluedExterior, swapExtendLayout]
  · rw [Finset.sum_eq_single (fun _ : Bool => s)]
    · simp [g, s]
    · intro b _ hb
      have hn : ¬ (b false = s ∧ b true = s) := by
        rintro ⟨hf,ht⟩
        apply hb
        funext c
        cases c
        · exact hf
        · exact ht
      simp [g,hn]
    · simp

theorem volume_swapExtend {X : Type} [Fintype X] [CommSemiring R]
    (H : Network.{r,0,0,0} R (X ⊕ Unit)) : (swapExtend H).volume = H.volume + 36 := by
  have h := volume_glue (parallel (swapExtendParts H)) (swapExtendLayout X)
  rw [volume_parallel,Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_bool] at h
  change (swapExtend H).volume + 2 =
    H.volume + ((bitSwap (R := R)).volume + (splitter (R := R)).volume) at h
  rw [volume_bitSwap, volume_splitter] at h
  omega

def swapSplit (n : ℕ) : SwapLane ⊕ (SwapLane × Fin n) ≃ SwapLane × Fin (n+1) where
  toFun
    | .inl b => (b,0)
    | .inr (b,i) => (b,i.succ)
  invFun
    | (b,i) => Fin.cases (.inl b) (fun j => .inr (b,j)) i
  left_inv := by
    rintro (b | ⟨b,i⟩) <;> rfl
  right_inv := by
    rintro ⟨b,i⟩
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

def swapBaseLayout : Fin 1 ≃ (SwapLane × Fin 0) ⊕ Unit where
  toFun _ := .inr ()
  invFun _ := 0
  left_inv i := Subsingleton.elim _ i
  right_inv := by
    rintro (⟨_,i⟩ | u)
    · exact i.elim0
    · cases u; rfl

def swapWord [CommSemiring R] :
    (n : ℕ) → Network.{r,0,0,0} R ((SwapLane × Fin n) ⊕ Unit)
  | 0 => (singleGate (R := R) 1 (fun _ => 1)).relabel swapBaseLayout
  | n+1 => (swapExtend (swapWord n)).relabel
      (Equiv.sumCongr (swapSplit n) (Equiv.refl Unit))

def swapWordAccept (n : ℕ) (u : ((SwapLane × Fin n) ⊕ Unit) → Bool) : Prop :=
  ∀ i : Fin n, ∀ b : Bool, u (.inl ((true,b),i)) =
    u (.inl ((false, xor b (u (.inr ()))),i))

instance (n : ℕ) (u : ((SwapLane × Fin n) ⊕ Unit) → Bool) : Decidable (swapWordAccept n u) :=
  inferInstanceAs (Decidable (∀ _i : Fin n, ∀ _b : Bool, _))

theorem swapWordAccept_zero (u : ((SwapLane × Fin 0) ⊕ Unit) → Bool) :
    swapWordAccept 0 u := fun i => i.elim0

theorem swapWordAccept_succ (n : ℕ) (u : ((SwapLane × Fin (n+1)) ⊕ Unit) → Bool) :
    swapWordAccept (n+1) u ↔
      swapWordAccept n (swapTail (u ∘ ⇑(Equiv.sumCongr (swapSplit n) (Equiv.refl Unit)))
        (u (.inr ()))) ∧
      swapHead (u ∘ ⇑(Equiv.sumCongr (swapSplit n) (Equiv.refl Unit))) (u (.inr ())) := by
  constructor
  · intro h
    refine ⟨fun i b => h i.succ b, ?_, ?_⟩
    · simpa [Function.comp_def,swapHead,swapSplit] using h 0 false
    · simpa [Function.comp_def,swapHead,swapSplit] using h 0 true
  · rintro ⟨ht,hf,hg⟩ i b
    refine Fin.cases ?_ (fun j => ht j b) i
    cases b
    · simpa [Function.comp_def,swapHead,swapSplit] using hf
    · simpa [Function.comp_def,swapHead,swapSplit] using hg

theorem eval_swapWord [CommSemiring R] (n : ℕ) (u : ((SwapLane × Fin n) ⊕ Unit) → Bool) :
    (swapWord (R := R) n).eval u = if swapWordAccept n u then 1 else 0 := by
  induction n with
  | zero =>
    unfold swapWord
    rw [eval_relabel, eval_singleGate]
    simp [swapWordAccept_zero]
  | succ n ih =>
    unfold swapWord
    rw [eval_relabel, eval_swapExtend, ih]
    rw [if_congr (swapWordAccept_succ n u) rfl rfl]
    change (if _ then (1 : R) else 0) * (if _ then 1 else 0) = _
    split_ifs <;> simp_all

theorem volume_swapWord [CommSemiring R] (n : ℕ) :
    (swapWord (R := R) n).volume = 2 + 36*n := by
  induction n with
  | zero =>
    unfold swapWord
    rw [volume_relabel_eq,volume_singleGate]
    rfl
  | succ n ih =>
    unfold swapWord
    rw [volume_relabel_eq,volume_swapExtend,ih]
    omega

#print axioms eval_swapExtend
#print axioms volume_swapExtend
#print axioms eval_swapWord
#print axioms volume_swapWord

end Mathproofs.MatrixExponent.Network

