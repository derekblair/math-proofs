import Mathproofs.MatrixExponent.ComparatorBridge
import Mathproofs.MatrixExponent.WordSwap

/-! A finite-slot compare-and-exchange network, with exact semiring evaluation. -/
noncomputable section
namespace Mathproofs.MatrixExponent.Network

open scoped BigOperators
universe r
variable {R : Type r}

abbrev ExchangeBit (n : ℕ) := Bool × Fin n
abbrev ExchangePort (n : ℕ) := SwapLane × Fin n
abbrev ExchangeJoin (n : ℕ) := (ExchangeBit n ⊕ ExchangeBit n) ⊕ Unit
abbrev ExchangePart (n : ℕ) := Unit ⊕ (Unit ⊕ ExchangeBit n)

abbrev exchangeArity (n : ℕ) : ExchangePart n → Type
  | .inl _ => ExchangeBit n ⊕ Unit
  | .inr (.inl _) => ExchangePort n ⊕ Unit
  | .inr (.inr _) => Fin 3

instance (n : ℕ) (p : ExchangePart n) : Fintype (exchangeArity n p) := by
  rcases p with u | (v | x) <;> unfold exchangeArity <;> infer_instance

def exchangeParts [CommSemiring R] (n : ℕ) (p : ExchangePart n) :
    Network.{r,0,0,0} R (exchangeArity n p) :=
  match p with
  | .inl _ => cmpWord false n
  | .inr (.inl _) => swapWord n
  | .inr (.inr _) => splitter

def exchangeLayout (n : ℕ) :
    (Σ p : ExchangePart n, exchangeArity n p) ≃ ExchangePort n ⊕ (ExchangeJoin n × Bool) where
  toFun
    | ⟨.inl _, .inl (b,i)⟩ => .inr (.inl (.inl (!b,i)),true)
    | ⟨.inl _, .inr _⟩ => .inr (.inr (),false)
    | ⟨.inr (.inl _), .inl ((false,b),i)⟩ => .inr (.inl (.inr (b,i)),true)
    | ⟨.inr (.inl _), .inl ((true,b),i)⟩ => .inl ((true,b),i)
    | ⟨.inr (.inl _), .inr _⟩ => .inr (.inr (),true)
    | ⟨.inr (.inr (b,i)), j⟩ =>
        ![Sum.inl ((false,b),i), Sum.inr (Sum.inl (Sum.inl (b,i)),false),
          Sum.inr (Sum.inl (Sum.inr (b,i)),false)] j
  invFun
    | .inl ((false,b),i) => ⟨.inr (.inr (b,i)), 0⟩
    | .inl ((true,b),i) => ⟨.inr (.inl ()), .inl ((true,b),i)⟩
    | .inr (.inl (.inl (b,i)),false) => ⟨.inr (.inr (b,i)), 1⟩
    | .inr (.inl (.inl (b,i)),true) => ⟨.inl (), .inl (!b,i)⟩
    | .inr (.inl (.inr (b,i)),false) => ⟨.inr (.inr (b,i)), 2⟩
    | .inr (.inl (.inr (b,i)),true) => ⟨.inr (.inl ()), .inl ((false,b),i)⟩
    | .inr (.inr _,false) => ⟨.inl (), .inr ()⟩
    | .inr (.inr _,true) => ⟨.inr (.inl ()), .inr ()⟩
  left_inv := by
    rintro ⟨p,s⟩
    rcases p with u | (v | ⟨b,i⟩)
    · cases u
      rcases s with ⟨b,i⟩ | w
      · cases b <;> rfl
      · cases w; rfl
    · cases v
      rcases s with ⟨⟨d,b⟩,i⟩ | w
      · cases d <;> rfl
      · cases w; rfl
    · change Fin 3 at s
      fin_cases s <;> rfl
  right_inv := by
    rintro (⟨⟨d,b⟩,i⟩ | ⟨( (⟨b,i⟩ | ⟨b,i⟩) | u ),t⟩)
    · cases d <;> rfl
    · cases t <;> cases b <;> rfl
    · cases t <;> rfl
    · cases u; cases t <;> rfl

def exchangeWord [CommSemiring R] (n : ℕ) : Network.{r,0,0,0} R (ExchangePort n) :=
  (parallel (exchangeParts (R := R) n)).glue (exchangeLayout n)

def exchangeSelector (n : ℕ) (u : ExchangePort n → Bool) : Bool :=
  cmpCarry false n (fun (b,i) => u ((false,!b),i))

def exchangeWires (n : ℕ) (u : ExchangePort n → Bool) : ExchangeJoin n → Bool
  | .inl (.inl (b,i)) => u ((false,b),i)
  | .inl (.inr (b,i)) => u ((false,b),i)
  | .inr _ => exchangeSelector n u

def exchangeCopy (n : ℕ) (u : ExchangePort n → Bool) (w : ExchangeJoin n → Bool) : Prop :=
  ∀ x : ExchangeBit n, w (.inl (.inl x)) = u ((false,x.1),x.2) ∧
    w (.inl (.inr x)) = u ((false,x.1),x.2)

instance (n : ℕ) (u : ExchangePort n → Bool) (w : ExchangeJoin n → Bool) :
    Decidable (exchangeCopy n u w) := inferInstanceAs (Decidable (∀ _x : ExchangeBit n, _ ∧ _))

def exchangeAccept (n : ℕ) (u : ExchangePort n → Bool) : Prop :=
  ∀ i : Fin n, ∀ b : Bool, u ((true,b),i) =
    u ((false, xor b (exchangeSelector n u)),i)

instance (n : ℕ) (u : ExchangePort n → Bool) : Decidable (exchangeAccept n u) :=
  inferInstanceAs (Decidable (∀ _i : Fin n, ∀ _b : Bool, _))

def exchangeCmpInput (n : ℕ) (w : ExchangeJoin n → Bool) : ExchangeBit n ⊕ Unit → Bool
  | .inl (b,i) => w (.inl (.inl (!b,i)))
  | .inr _ => w (.inr ())

def exchangeSwapInput (n : ℕ) (u : ExchangePort n → Bool) (w : ExchangeJoin n → Bool) :
    ExchangePort n ⊕ Unit → Bool
  | .inl ((false,b),i) => w (.inl (.inr (b,i)))
  | .inl ((true,b),i) => u ((true,b),i)
  | .inr _ => w (.inr ())

theorem exchangeCopy_wires (n : ℕ) (u : ExchangePort n → Bool) :
    exchangeCopy n u (exchangeWires n u) := fun _ => ⟨rfl,rfl⟩

theorem exchangeWires_unique (n : ℕ) (u : ExchangePort n → Bool) (w : ExchangeJoin n → Bool)
    (h : exchangeCopy n u w) (hs : w (.inr ()) = exchangeSelector n u) :
    w = exchangeWires n u := by
  funext x
  rcases x with (a | b) | ⟨⟩
  · exact (h a).1
  · exact (h b).2
  · exact hs

theorem exchangeCmp_of_copy (n : ℕ) (u : ExchangePort n → Bool) (w : ExchangeJoin n → Bool)
    (h : exchangeCopy n u w) :
    cmpCarry false n (exchangeCmpInput n w ∘ Sum.inl) = exchangeSelector n u := by
  unfold exchangeSelector
  congr 1
  funext x
  exact (h (!x.1,x.2)).1

theorem exchangeSwap_of_wires (n : ℕ) (u : ExchangePort n → Bool) :
    swapWordAccept n (exchangeSwapInput n u (exchangeWires n u)) ↔ exchangeAccept n u := by
  rfl

theorem exchangeProduct [CommSemiring R] (n : ℕ)
    (u : ExchangePort n → Bool) (w : ExchangeJoin n → Bool) :
    (∏ x : ExchangeBit n, (if w (.inl (.inl x)) = u ((false,x.1),x.2) ∧
       w (.inl (.inr x)) = u ((false,x.1),x.2) then (1 : R) else 0)) =
       if exchangeCopy n u w then 1 else 0 := by
  classical
  split
  · rename_i h
    exact Finset.prod_eq_one fun x _ => ite_eq_left (h x)
  · rename_i h
    obtain ⟨x,hx⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)

theorem eval_exchangeWord [CommSemiring R] (n : ℕ) (u : ExchangePort n → Bool) :
    (exchangeWord (R := R) n).eval u = if exchangeAccept n u then 1 else 0 := by
  classical
  let f (w : ExchangeJoin n → Bool) : R :=
    (cmpWord (R := R) false n).eval (exchangeCmpInput n w) *
      ((swapWord n).eval (exchangeSwapInput n u w) *
       (if exchangeCopy n u w then 1 else 0))
  unfold exchangeWord
  rw [eval_glue]
  simp only [eval_parallel]
  trans ∑ w : ExchangeJoin n → Bool, f w
  · refine Finset.sum_equiv (Equiv.refl (ExchangeJoin n → Bool)) (by simp) ?_
    intro w _
    rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sum_type, Fintype.prod_unique]
    have hc : (fun s : ExchangeBit n ⊕ Unit =>
      gluedExterior (exchangeLayout n) u w ⟨.inl (),s⟩) = exchangeCmpInput n w := by
      funext s
      rcases s with ⟨b,i⟩ | ⟨⟩ <;> rfl
    have hs : (fun s : ExchangePort n ⊕ Unit =>
      gluedExterior (exchangeLayout n) u w ⟨.inr (.inl ()),s⟩) = exchangeSwapInput n u w := by
      funext s
      rcases s with ⟨⟨d,b⟩,i⟩ | ⟨⟩
      · cases d <;> rfl
      · rfl
    change (cmpWord (R := R) false n).eval _ *
      ((swapWord n).eval _ * (∏ x : ExchangeBit n, (splitter (R := R)).eval _)) = f w
    rw [hc,hs]
    have ht : (∏ x : ExchangeBit n, (splitter (R := R)).eval
      (fun s => gluedExterior (exchangeLayout n) u w ⟨.inr (.inr x),s⟩)) =
      if exchangeCopy n u w then 1 else 0 := by
      rw [← exchangeProduct (R := R) n u w]
      apply Finset.prod_congr rfl
      rintro ⟨b,i⟩ _
      rw [eval_splitter]
      rfl
    rw [ht]
  · rw [Finset.sum_eq_single (exchangeWires n u)]
    · have h := exchangeCopy_wires n u
      simp [f,eval_cmpWord,exchangeCmp_of_copy n u _ h, h, exchangeCmpInput,
        exchangeWires, eval_swapWord, exchangeSwap_of_wires]
    · intro w _ hw
      by_cases h : exchangeCopy n u w
      · have hn : w (.inr ()) ≠ exchangeSelector n u :=
          fun hs => hw (exchangeWires_unique n u w h hs)
        simp only [f,eval_cmpWord,exchangeCmp_of_copy n u w h, exchangeCmpInput, ite_eq_right hn, zero_mul]
      · simp [f,h]
    · simp

theorem volume_exchangeWord [CommSemiring R] (n : ℕ) :
    (exchangeWord (R := R) n).volume = 3 + 58*n := by
  have h := volume_glue (parallel (exchangeParts (R := R) n)) (exchangeLayout n)
  rw [volume_parallel, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_sum_type, Fintype.sum_unique] at h
  change (exchangeWord (R := R) n).volume + Fintype.card (ExchangeJoin n) =
    (cmpWord (R := R) false n).volume +
      ((swapWord (R := R) n).volume + ∑ _ : ExchangeBit n, (splitter (R := R)).volume) at h
  rw [volume_cmpWord,volume_swapWord,volume_splitter] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ExchangeJoin, ExchangeBit, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_unit, Nat.cast_id] at h
  omega

theorem exchangeSelector_eq_lt (n : ℕ) (u : ExchangePort n → Bool) :
    exchangeSelector n u =
      decide (WordComparator.value n (fun i => u ((false,true),i)) <
        WordComparator.value n (fun i => u ((false,false),i))) := by
  rw [exchangeSelector,cmpCarry_eq_wordCarry,WordComparator.carry_lt]
  rfl

theorem exchangeAccept_min_max (n : ℕ) (u : ExchangePort n → Bool)
    (ha : exchangeAccept n u) :
    WordComparator.value n (fun i => u ((true,false),i)) =
        min (WordComparator.value n (fun i => u ((false,false),i)))
          (WordComparator.value n (fun i => u ((false,true),i))) ∧
      WordComparator.value n (fun i => u ((true,true),i)) =
        max (WordComparator.value n (fun i => u ((false,false),i)))
          (WordComparator.value n (fun i => u ((false,true),i))) := by
  let l := WordComparator.value n (fun i => u ((false,false),i))
  let r := WordComparator.value n (fun i => u ((false,true),i))
  change _ = min l r ∧ _ = max l r
  by_cases h : r < l
  · have hs : exchangeSelector n u = true := by
      rw [exchangeSelector_eq_lt]
      exact decide_eq_true h
    have hl : (fun i => u ((true,false),i)) = (fun i => u ((false,true),i)) := by
      funext i
      simpa [hs] using ha i false
    have hr : (fun i => u ((true,true),i)) = (fun i => u ((false,false),i)) := by
      funext i
      simpa [hs] using ha i true
    rw [hl,hr]
    exact ⟨(min_eq_right h.le).symm,(max_eq_left h.le).symm⟩
  · have hs : exchangeSelector n u = false := by
      rw [exchangeSelector_eq_lt]
      exact decide_eq_false h
    have hl : (fun i => u ((true,false),i)) = (fun i => u ((false,false),i)) := by
      funext i
      simpa [hs] using ha i false
    have hr : (fun i => u ((true,true),i)) = (fun i => u ((false,true),i)) := by
      funext i
      simpa [hs] using ha i true
    rw [hl,hr]
    exact ⟨(min_eq_left (Nat.le_of_not_gt h)).symm,(max_eq_right (Nat.le_of_not_gt h)).symm⟩

#print axioms exchangeAccept_min_max

#print axioms exchangeWires_unique
#print axioms eval_exchangeWord
#print axioms volume_exchangeWord
#print axioms exchangeSelector_eq_lt

end Mathproofs.MatrixExponent.Network
