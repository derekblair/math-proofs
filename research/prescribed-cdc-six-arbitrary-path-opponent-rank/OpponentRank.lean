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

abbrev Bits (ι : Type) := ι → Bool
def high {ι} (w : Word ι) : Bits ι := fun i => (w i).1
def low {ι} (w : Word ι) : Bits ι := fun i => (w i).2
def vadd {ι} (u v : Bits ι) : Bits ι := fun i => u i ^^ v i

def R0 {ι} (w : Word ι) : Word ι := fun i => ((w i).2, (w i).1 ^^ (w i).2)
def tau0 {ι} (w : Word ι) : Word ι := fun i => ((w i).1, (w i).1 ^^ (w i).2)

def Proj {ι} (Q : Word ι → Prop) (a : Bits ι) := ∃ q, Q q ∧ low q = a
def sumset {ι} (A B : Bits ι → Prop) (z : Bits ι) :=
  ∃ a b, A a ∧ B b ∧ z = vadd a b

def HAt {ι} (even : Bits ι → Prop) (P : Word ι → Prop) (v : Bits ι) :=
  ∃ a, low a = v ∧ ∀ e, even e → P (hshift a e)
def VAt {ι} (even : Bits ι → Prop) (P : Word ι → Prop) (p : Bits ι) :=
  ∃ a, high a = p ∧ ∀ e, even e → P (vshift a e)

theorem h_at_step {ι} {even : Bits ι → Prop} {P Q : Word ι → Prop}
    {v b : Bits ι} (ha : HAt even P v) (qb : Proj Q b) :
    VAt even (fork R0 P Q) (vadd v b) := by
  rcases ha with ⟨a,rfl,ha⟩
  rcases qb with ⟨q,hq,rfl⟩
  refine ⟨add (L a) (R0 q),rfl,?_⟩
  intro e he
  refine ⟨hshift a e,q,ha e he,hq,?_⟩
  funext i
  change (_, (((a i).1 ^^ (R0 q i).2) ^^ e i)) =
    (_, (((a i).1 ^^ e i) ^^ (R0 q i).2))
  rw [xor_swap (a i).1 (R0 q i).2 (e i)]
  rfl

theorem v_at_step {ι} {even : Bits ι → Prop} {P Q : Word ι → Prop}
    {p b : Bits ι} (va : VAt even P p) (qb : Proj Q b)
    (qt : ∀ q, Q q → Q (tau0 q)) :
    HAt even (fork R0 P Q) (vadd p b) := by
  rcases va with ⟨a,rfl,ha⟩
  rcases qb with ⟨q,hq,rfl⟩
  refine ⟨add (L a) (R0 (tau0 q)), ?_, ?_⟩
  · funext i
    change ((a i).1 ^^ ((q i).1 ^^ ((q i).1 ^^ (q i).2))) =
      ((a i).1 ^^ (q i).2)
    rw [xor_cancel]
  · intro e he
    refine ⟨vshift a e,tau0 q,ha e he,qt q hq,?_⟩
    funext i
    change ((((a i).2 ^^ (R0 (tau0 q) i).1) ^^ e i), _) =
      ((((a i).2 ^^ e i) ^^ (R0 (tau0 q) i).1), _)
    rw [xor_swap (a i).2 (R0 (tau0 q) i).1 (e i)]
    rfl

def Slab {ι} (horizontal : Bool) (even : Bits ι → Prop)
    (P : Word ι → Prop) (A : Bits ι → Prop) :=
  ∀ a, A a → if horizontal then HAt even P a else VAt even P a

theorem slab_step {ι} {even : Bits ι → Prop} {P Q : Word ι → Prop} {A}
    (horizontal : Bool) (h : Slab horizontal even P A)
    (qt : ∀ q, Q q → Q (tau0 q)) :
    Slab (!horizontal) even (fork R0 P Q) (sumset A (Proj Q)) := by
  intro a ha
  rcases ha with ⟨p,q,hp,hq,rfl⟩
  have d := h p hp
  cases horizontal with
  | false => exact v_at_step d hq qt
  | true => exact h_at_step d hq

def anchors {ι} (A : Bits ι → Prop) (qs : List (Word ι → Prop)) : Bits ι → Prop :=
  qs.foldl (fun s q => sumset s (Proj q)) A

theorem slab_path {ι} {even : Bits ι → Prop} {P : Word ι → Prop}
    {A : Bits ι → Prop} (qs : List (Word ι → Prop)) (horizontal : Bool)
    (h : Slab horizontal even P A)
    (qt : ∀ Q ∈ qs, ∀ q, Q q → Q (tau0 q)) :
    Slab (qs.foldl (fun h _ => !h) horizontal)
      even (walk R0 P qs) (anchors A qs) := by
  induction qs generalizing P A horizontal with
  | nil => exact h
  | cons Q t ih =>
    have dh := slab_step horizontal h (qt Q (by simp))
    exact ih (!horizontal) dh (fun Q hQ => qt Q (by simp [hQ]))

#print axioms h_at_step
#print axioms v_at_step
#print axioms slab_path

def High {ι} (Q : Word ι → Prop) (p : Bits ι) :=
  ∃ q, Q q ∧ high q = p

def fullFork {ι} (P Q : Word ι → Prop) (z : Word ι) :=
  fork R0 P Q z ∨ ∃ w, fork R0 P Q w ∧ z = tau0 w

theorem exact_high_projection {ι} {P Q : Word ι → Prop} (z : Bits ι) :
    High (fullFork P Q) z ↔ sumset (Proj P) (Proj Q) z := by
  have first : ∀ w, fork R0 P Q w → sumset (Proj P) (Proj Q) (high w) := by
    intro w hw
    rcases hw with ⟨a,b,ha,hb,rfl⟩
    exact ⟨low a,low b,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,rfl⟩
  constructor
  · rintro ⟨w,hw,rfl⟩
    rcases hw with h | ⟨u,hu,rfl⟩
    · exact first w h
    · exact first u hu
  · rintro ⟨_,_,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨add (L a) (R0 b),Or.inl ⟨a,b,ha,hb,rfl⟩,rfl⟩

theorem align_iff {ι} (a b z : Bits ι) :
    vadd a b = z ↔ a = vadd z b := by
  constructor
  · rintro rfl
    funext i
    change a i = (((a i) ^^ (b i)) ^^ (b i))
    cases a i <;> cases b i <;> rfl
  · rintro rfl
    funext i
    change (((z i) ^^ (b i)) ^^ (b i)) = z i
    cases z i <;> cases b i <;> rfl

#print axioms exact_high_projection
#print axioms align_iff
end CarryLines
