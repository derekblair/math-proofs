import Std
namespace CarryLines

abbrev Word (ι : Type) := ι → Bool × Bool

def hshift {ι : Type} (w : Word ι) (e : ι → Bool) : Word ι :=
  fun i => ((w i).1 ^^ e i, (w i).2)

def vshift {ι : Type} (w : Word ι) (e : ι → Bool) : Word ι :=
  fun i => ((w i).1, (w i).2 ^^ e i)

def add {ι : Type} (a b : Word ι) : Word ι :=
  fun i => ((a i).1 ^^ (b i).1, (a i).2 ^^ (b i).2)

def L {ι : Type} (a : Word ι) : Word ι := fun i => ((a i).2,(a i).1)

def H {ι : Type} (even : (ι → Bool) → Prop) (P : Word ι → Prop) :=
  ∃ w, ∀ e, even e → P (hshift w e)

def V {ι : Type} (even : (ι → Bool) → Prop) (P : Word ι → Prop) :=
  ∃ w, ∀ e, even e → P (vshift w e)

def fork {ι : Type} (R : Word ι → Word ι)
    (P Q : Word ι → Prop) : Word ι → Prop :=
  fun z => ∃ p q, P p ∧ Q q ∧ z = add (L p) (R q)

theorem xor_swap (a b c : Bool) :
    ((a ^^ b) ^^ c) = ((a ^^ c) ^^ b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem h_to_v {ι : Type} {even : (ι → Bool) → Prop}
    {P Q : Word ι → Prop} {R : Word ι → Word ι}
    (h : H even P) (q : ∃ z, Q z) : V even (fork R P Q) := by
  rcases h with ⟨w,hw⟩
  rcases q with ⟨b,hb⟩
  refine ⟨add (L w) (R b), ?_⟩
  intro e he
  refine ⟨hshift w e,b,hw e he,hb,?_⟩
  funext i
  change (_, (((w i).1 ^^ (R b i).2) ^^ e i)) =
    (_, (((w i).1 ^^ e i) ^^ (R b i).2))
  rw [xor_swap (w i).1 (R b i).2 (e i)]
  rfl

theorem v_to_h {ι : Type} {even : (ι → Bool) → Prop}
    {P Q : Word ι → Prop} {R : Word ι → Word ι}
    (h : V even P) (q : ∃ z, Q z) : H even (fork R P Q) := by
  rcases h with ⟨w,hw⟩
  rcases q with ⟨b,hb⟩
  refine ⟨add (L w) (R b), ?_⟩
  intro e he
  refine ⟨vshift w e,b,hw e he,hb,?_⟩
  funext i
  change ((((w i).2 ^^ (R b i).1) ^^ e i), _) =
    ((((w i).2 ^^ e i) ^^ (R b i).1), _)
  rw [xor_swap (w i).2 (R b i).1 (e i)]
  rfl

theorem advance {ι : Type} {even : (ι → Bool) → Prop}
    {P Q : Word ι → Prop} {R : Word ι → Word ι}
    (h : H even P ∧ V even P) (q : ∃ z, Q z) :
    H even (fork R P Q) ∧ V even (fork R P Q) :=
  ⟨v_to_h h.2 q, h_to_v h.1 q⟩

def walk {ι : Type} (R : Word ι → Word ι)
    (P : Word ι → Prop) (qs : List (Word ι → Prop)) : Word ι → Prop :=
  qs.foldl (fork R) P

theorem arbitrary_path {ι : Type} {even : (ι → Bool) → Prop}
    {P : Word ι → Prop} {R : Word ι → Word ι}
    (qs : List (Word ι → Prop))
    (h : H even P ∧ V even P) (q : ∀ Q ∈ qs, ∃ z, Q z) :
    H even (walk R P qs) ∧ V even (walk R P qs) := by
  induction qs generalizing P with
  | nil => exact h
  | cons a as ih =>
    exact ih (advance h (q a (by simp)))
      (fun Q hQ => q Q (by simp [hQ]))

theorem xor_cancel (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  cases a <;> cases b <;> rfl

theorem vertical_meets {ι : Type} {even : (ι → Bool) → Prop}
    {P : Word ι → Prop} {w q : Word ι}
    (line : ∀ e, even e → P (vshift w e))
    (sameHigh : ∀ i, (w i).1 = (q i).1)
    (parity : even (fun i => (w i).2 ^^ (q i).2)) : P q := by
  have e : q = vshift w (fun i => (w i).2 ^^ (q i).2) := by
    funext i
    change q i = ((w i).1, (w i).2 ^^ ((w i).2 ^^ (q i).2))
    rw [sameHigh i, xor_cancel]
  rw [e]
  exact line _ parity

theorem horizontal_meets {ι : Type} {even : (ι → Bool) → Prop}
    {P : Word ι → Prop} {w q : Word ι}
    (line : ∀ e, even e → P (hshift w e))
    (sameLow : ∀ i, (w i).2 = (q i).2)
    (parity : even (fun i => (w i).1 ^^ (q i).1)) : P q := by
  have e : q = hshift w (fun i => (w i).1 ^^ (q i).1) := by
    funext i
    change q i = ((w i).1 ^^ ((w i).1 ^^ (q i).1), (w i).2)
    rw [sameLow i, xor_cancel]
  rw [e]
  exact line _ parity

#print axioms vertical_meets
#print axioms horizontal_meets
#print axioms arbitrary_path
end CarryLines
