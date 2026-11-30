import Std
namespace CorridorPumping
abbrev Color := Bool × Bool
abbrev Word (ι : Type) := ι → Color
abbrev WordSet (ι : Type) := Word ι → Prop
def cadd (a b : Color) : Color := (a.1 ^^ b.1,a.2 ^^ b.2)
def add {ι} (a b : Word ι) : Word ι := fun i => cadd (a i) (b i)
def L {ι} (u : Word ι) : Word ι := fun i => ((u i).2,(u i).1)
def tau {ι} (u : Word ι) : Word ι := fun i => ((u i).1,(u i).1 ^^ (u i).2)
def av {ι} (d : ι → Bool) : Word ι := fun i => (false,d i)
def bv {ι} (d : ι → Bool) : Word ι := fun i => (d i,false)
def cv {ι} (d : ι → Bool) : Word ι := fun i => (d i,d i)
def bits {ι} (u v : ι → Bool) : ι → Bool := fun i => u i ^^ v i

theorem xor_collapse (a b : Bool) : ((a ^^ b) ^^ b) = a := by
  cases a <;> cases b <;> rfl
theorem xor_order (a b c : Bool) : ((a ^^ b) ^^ c) = (a ^^ (b ^^ c)) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem xor_comm (a b : Bool) : (a ^^ b) = (b ^^ a) := by
  cases a <;> cases b <;> rfl
theorem xor_join (a b c : Bool) : ((a ^^ b) ^^ (c ^^ b)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem add_assoc {ι} (a b c : Word ι) : add (add a b) c = add a (add b c) := by
  funext i
  simp [add,cadd]
theorem add_comm {ι} (a b : Word ι) : add a b = add b a := by
  funext i
  simp [add,cadd,xor_comm]
theorem cancel_twice {ι} (a b : Word ι) : add (add a b) b = a := by
  funext i
  simp [add,cadd]
theorem Ladd {ι} (a b : Word ι) : L (add a b) = add (L a) (L b) := rfl
theorem Linv {ι} (a : Word ι) : L (L a) = a := by
  funext i; exact Prod.eta (a i)
theorem Lc {ι} (d : ι → Bool) : L (cv d) = cv d := rfl
theorem Lb {ι} (d : ι → Bool) : L (bv d) = av d := rfl
theorem tauadd {ι} (a b : Word ι) : tau (add a b) = add (tau a) (tau b) := by
  funext i
  rcases h : a i with ⟨a0,a1⟩
  rcases g : b i with ⟨b0,b1⟩
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> simp [tau, add, cadd, h, g]
theorem tauinv {ι} (a : Word ι) : tau (tau a) = a := by
  funext i
  rcases h : a i with ⟨b,c⟩
  cases b <;> cases c <;> simp [tau,h]
theorem tauB {ι} (d : ι → Bool) : tau (bv d) = cv d := by
  funext i; cases h : d i <;> simp [tau,bv,cv,h]
theorem tauC {ι} (d : ι → Bool) : tau (cv d) = bv d := by
  funext i; cases h : d i <;> simp [tau,bv,cv,h]
theorem addBC {ι} (d : ι → Bool) : add (bv d) (cv d) = av d := by
  funext i; cases h : d i <;> simp [add,cadd,av,bv,cv,h]
theorem addCTau {ι} (d : ι → Bool) : add (cv d) (tau (cv d)) = av d := by
  rw [tauC,add_comm]; exact addBC d
theorem addCC {ι} (u v : ι → Bool) : add (cv u) (cv v) = cv (bits u v) := rfl

def Stable {ι} (S : WordSet ι) := ∀ w, S w ↔ S (tau w)
def Period {ι} (S : WordSet ι) (d : Word ι) := ∀ w, S w ↔ S (add w d)
def shift {ι} (S : WordSet ι) (d : Word ι) : WordSet ι := fun w => S (add w d)
def affine {ι} (S : WordSet ι) (d : Word ι) : WordSet ι := fun w => S (L (add w d))

theorem add_period {ι} {P : WordSet ι} {a b : Word ι}
    (pa : Period P a) (pb : Period P b) : Period P (add a b) := by
  intro w
  rw [←add_assoc]
  exact (pa w).trans (pb (add w a))
theorem tau_period {ι} {P : WordSet ι} {d : Word ι}
    (st : Stable P) (per : Period P d) : Period P (tau d) := by
  intro w
  have h := ((st w).trans (per (tau w))).trans (st (add (tau w) d))
  simpa only [tauadd,tauinv] using h
theorem translated_tau_period {ι} {P : WordSet ι} {d : Word ι}
    (st : Stable P) (st' : Stable (shift P d)) :
    Period P (add d (tau d)) := by
  intro w
  have a := st' (add w d)
  change (P (add (add w d) d) ↔ P (add (tau (add w d)) d)) at a
  rw [cancel_twice,tauadd,add_assoc,add_comm (tau d) d] at a
  have b := a.trans (st (add (tau w) (add d (tau d))))
  simpa only [tauadd,tauinv,add_comm (tau d) d] using b

theorem lift_A_period {ι} {P : WordSet ι} {d : ι → Bool} {a : Word ι}
    (p : Period P (av d)) : Period (affine P a) (bv d) := by
  intro w
  change P (L (add w a)) ↔ P (L (add (add w (bv d)) a))
  have h : L (add (add w (bv d)) a) = add (L (add w a)) (av d) := by
    rw [add_assoc,add_comm (bv d) a,←add_assoc,Ladd,Lb]
  rw [h]
  exact p (L (add w a))

theorem double_mono {ι} (P : WordSet ι) (u v : ι → Bool) :
    affine (affine P (cv u)) (cv v) = shift P (cv (bits u v)) := by
  funext w
  unfold affine shift
  rw [Ladd,Linv,Lc,add_assoc,add_comm (cv v) (cv u),addCC]

theorem distinct_mono_periods {ι} {P : WordSet ι} {u v : ι → Bool}
    (s0 : Stable P) (s1 : Stable (affine P (cv u)))
    (s2 : Stable (affine (affine P (cv u)) (cv v))) :
    Period (affine P (cv u)) (bv (bits u v)) ∧
    Period (affine P (cv u)) (av (bits u v)) := by
  rw [double_mono] at s2
  have per := translated_tau_period s0 s2
  rw [addCTau] at per
  have b := lift_A_period (a := cv u) per
  have c := tau_period s1 b
  rw [tauB] at c
  have a := add_period b c
  rw [addBC] at a
  exact ⟨b,a⟩

theorem equal_translates_period {ι} {P : WordSet ι} {x y : Word ι}
    (eq : shift P x = shift P y) : Period P (add x y) := by
  intro w
  have e := congrArg (fun j : WordSet ι => j (add w x)) eq
  change P (add (add w x) x) = P (add (add w x) y) at e
  rw [cancel_twice,add_assoc] at e
  exact Iff.of_eq e

theorem tauA {ι} (u : ι → Bool) : tau (av u) = av u := by
  funext i; simp [tau,av]
theorem addAC {ι} (u : ι → Bool) : add (av u) (cv u) = bv u := by
  funext i;cases h : u i <;> simp [add,cadd,av,bv,cv,h]
theorem palindrome {ι} (w : Word ι) :
    tau (L (tau (L (tau w)))) = L w := by
  funext i
  rcases h : w i with ⟨a,b⟩
  cases a <;> cases b <;> simp [tau,L,h]

theorem stable_recenter {ι} {P : WordSet ι} (st : Stable P) (u : ι → Bool) :
    Stable (shift P (av u)) := by
  intro w
  change P (add w (av u)) ↔ P (add (tau w) (av u))
  simpa only [tauadd,tauA] using st (add w (av u))

theorem recenter_mono {ι} (P : WordSet ι) (u : ι → Bool) :
    shift (affine P (cv u)) (av u) = fun w => shift P (av u) (L w) := by
  funext w
  change P (L (add (add w (av u)) (cv u))) = P (add (L w) (av u))
  rw [add_assoc,addAC,Ladd,Lb]

theorem invariant_L {ι} {P : WordSet ι} (s0 : Stable P)
    (s1 : Stable (fun x => P (L x))) :
    ∀ w, P w ↔ P (L w) := by
  intro w
  have c := s1 (L (tau w))
  change P (L (L (tau w))) ↔ P (L (tau (L (tau w)))) at c
  rw [Linv] at c
  have d := ((s0 w).trans c).trans (s0 (L (tau (L (tau w)))))
  simpa only [palindrome] using d

theorem unchanged_mono {ι} {P : WordSet ι} (u : ι → Bool)
    (s0 : Stable P) (s1 : Stable (affine P (cv u))) :
    affine P (cv u) = P := by
  have a := stable_recenter s0 u
  have b := stable_recenter s1 u
  rw [recenter_mono] at b
  have c := invariant_L a b
  have e : shift (affine P (cv u)) (av u) = shift P (av u) := by
    rw [recenter_mono]
    funext w
    exact propext (c w).symm
  funext w
  have h := congrArg (fun P : WordSet ι => P (add w (av u))) e
  change affine P (cv u) (add (add w (av u)) (av u)) =
    P (add (add w (av u)) (av u)) at h
  simpa only [cancel_twice] using h

#print axioms unchanged_mono

theorem shift_period {ι} {P : WordSet ι} {d t : Word ι}
    (per : Period P d) : Period (shift P t) d := by
  intro w
  change P (add w t) ↔ P (add (add w d) t)
  rw [add_assoc,add_comm d t,←add_assoc]
  exact per (add w t)

theorem pure_of_diagonal {ι} {P : WordSet ι} {d : ι → Bool}
    (st : Stable P) (per : Period P (cv d)) :
    Period P (bv d) ∧ Period P (av d) := by
  have b := tau_period st per
  rw [tauC] at b
  have a := add_period b per
  rw [addBC] at a
  exact ⟨b,a⟩

def R {ι} (u : Word ι) : Word ι := fun i => ((u i).2,(u i).1 ^^ (u i).2)
theorem r_tau_difference {ι} (q : Word ι) :
    add (R q) (R (tau q)) = cv (fun i => (q i).1) := by
  funext i
  rcases h : q i with ⟨a,b⟩
  cases a <;> cases b <;> simp [R,tau,add,cadd,cv,h]

#print axioms pure_of_diagonal
#print axioms r_tau_difference

def near (a b : Nat) := a ≤ b+1 ∧ b ≤ a+1
instance (a b : Nat) : Decidable (near a b) := by unfold near; infer_instance
def update (a b c d : Nat) : Nat × Nat :=
  (min 4 (min (a+c) (1+b+d)),min 4 (min (b+d) (1+a+c)))

theorem monotone_cap : ∀ a b c d : Fin 5,
    near a.val b.val →
    a.val ≤ (update a b c d).1 ∧ b.val ≤ (update a b c d).2 := by decide

def mono (x : Bool) (p : Nat × Nat) : Nat × Nat :=
  if x then update p.1 p.2 1 0 else update p.1 p.2 0 1
theorem mono_stable : ∀ a b : Fin 5, ∀ x : Bool,
    near a.val b.val →
    mono x (mono x (mono x (a.val,b.val))) = mono x (mono x (a.val,b.val)) := by decide

def coreInteriorBound : Nat := (1014-10) + 31*6
def coreSizeBound : Nat := 62 + 61*coreInteriorBound
def exteriorHeightBound : Nat := (255-1) + 15*7
theorem numeric_core : coreInteriorBound = 1190 ∧ coreSizeBound = 72652 := by decide
theorem numeric_exterior : exteriorHeightBound = 359 := by decide
theorem numeric_factor : coreSizeBound + 2 = 72654 ∧ 72654 < 2^17 := by decide
#print axioms numeric_core
#print axioms numeric_factor

#print axioms translated_tau_period
#print axioms distinct_mono_periods
#print axioms monotone_cap
#print axioms mono_stable
end CorridorPumping
