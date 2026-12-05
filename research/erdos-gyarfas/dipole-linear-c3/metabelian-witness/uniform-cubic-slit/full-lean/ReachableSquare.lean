prelude
import Init.Prelude
import Init.Notation

namespace OrderTwoReachableSquare

universe u

/-- The two-sided orbit of base under step; no choice or finiteness. -/
inductive Orbit {F : Type u} (step : F → F) (base : F) : F → Prop where
  | base : Orbit step base base
  | forward (x) : Orbit step base x → Orbit step base (step x)
  | backward (x) : Orbit step base (step x) → Orbit step base x

/-- A map fixing one point and commuting with an injective transition
fixes its entire two-sided orbit. -/
theorem fixed_on_orbit {F : Type u} {step P : F → F} {z x : F}
    (hinj : ∀ {v w}, step v = step w → v = w)
    (hcomm : ∀ v, P (step v) = step (P v)) (hz : P z = z)
    (h : Orbit step z x) : P x = x :=
  Orbit.rec (motive := fun v _ => P v = v)
    hz
    (fun v _ hv => (hcomm v).trans (congrArg step hv))
    (fun v _ hv => hinj ((hcomm v).symm.trans hv))
    h

/-- If f(x)=T(x)+a has involutive linear part T and f² has just one
orbit, then T is identity. No finiteness, parity or Mathlib is used. -/
theorem affine_involution_of_reachable_square {F : Type u}
    (zero a : F) (add : F → F → F) (T : F → F)
    (assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (comm : ∀ x y, add x y = add y x)
    (cancel : ∀ {x y z}, add x z = add y z → x = y)
    (Tzero : T zero = zero)
    (Tadd : ∀ x y, T (add x y) = add (T x) (T y))
    (Tsq : ∀ x, T (T x) = x)
    (reach : ∀ x, Orbit (fun y => add (T (add (T y) a)) a) zero x) :
    ∀ x, T x = x :=
  let f := fun x => add (T x) a
  let c := add (T a) a
  let l := fun x => add x c
  let hs : ∀ x, f (f x) = l x :=
    fun x => (congrArg (fun x => add x a) ((Tadd (T x) a).trans
      (congrArg (fun x => add x (T a)) (Tsq x)))).trans (assoc x (T a) a)
  let hc : ∀ x, f (l x) = l (f x) :=
    fun x => (congrArg f (hs x).symm).trans (hs (f x))
  let hl : ∀ x, T (l x) = l (T x) :=
    fun x => cancel (z := a) ((hc x).trans ((assoc (T x) a c).trans
      ((congrArg (add (T x)) (comm a c)).trans (assoc (T x) c a).symm)))
  let hi : ∀ {v w}, l v = l w → v = w := fun h => cancel h
  let lift : ∀ x, Orbit (fun y => f (f y)) zero x → Orbit l zero x :=
    fun _ h => Orbit.rec (motive := fun v _ => Orbit l zero v)
      Orbit.base
      (fun v _ hv => cast (congrArg (Orbit l zero) (hs v).symm) (Orbit.forward v hv))
      (fun v _ hv => Orbit.backward v (cast (congrArg (Orbit l zero) (hs v)) hv))
      h
  fun x => fixed_on_orbit hi hl Tzero (lift x (reach x))

#print axioms affine_involution_of_reachable_square
end OrderTwoReachableSquare

namespace OrderTwoRecover

open OrderTwoReachableSquare
universe u

theorem orbit_trans {F : Type u} {s : F → F} {x y z : F}
    (h₀ : Orbit s x y) (h₁ : Orbit s y z) : Orbit s x z :=
  Orbit.rec (motive := fun z _ => Orbit s x z) h₀
    (fun _ _ ih => Orbit.forward _ ih) (fun _ _ ih => Orbit.backward _ ih) h₁

theorem orbit_symm {F : Type u} {s : F → F} {x y : F}
    (h : Orbit s x y) : Orbit s y x :=
  Orbit.rec (motive := fun z _ => Orbit s z x) Orbit.base
    (fun _ _ ih => orbit_trans (Orbit.backward _ Orbit.base) ih)
    (fun _ _ ih => orbit_trans (Orbit.forward _ Orbit.base) ih) h

theorem orbit_pos {F : Type u} {s p : F → F}
    (hc : ∀ x, p (s x) = s (p x)) {x y : F} (h : Orbit s x y) :
    Orbit s (p x) (p y) :=
  Orbit.rec (motive := fun z _ => Orbit s (p x) (p z)) Orbit.base
    (fun z _ ih => cast (congrArg (Orbit s (p x)) (hc z).symm) (Orbit.forward _ ih))
    (fun z _ ih => Orbit.backward _ (cast (congrArg (Orbit s (p x)) (hc z)) ih)) h

theorem orbit_neg {F : Type u} {s p : F → F}
    (hc : ∀ x, s (p (s x)) = p x) {x y : F} (h : Orbit s x y) :
    Orbit s (p x) (p y) :=
  Orbit.rec (motive := fun z _ => Orbit s (p x) (p z)) Orbit.base
    (fun z _ ih => Orbit.backward _ (cast (congrArg (Orbit s (p x)) (hc z).symm) ih))
    (fun z _ ih => cast (congrArg (Orbit s (p x)) (hc z)) (Orbit.forward _ ih)) h

/-- Rightmost-first reversible maps, defined here without algebraic imports. -/
structure Rev (F : Type u) where
  run : F → F
  rev : F → F
  left : ∀ x, rev (run x) = x
  right : ∀ x, run (rev x) = x

def Rev.one (F : Type u) : Rev F := ⟨(fun x => x), (fun x => x), (fun _ => rfl), (fun _ => rfl)⟩
def Rev.inv {F : Type u} (p : Rev F) : Rev F := ⟨p.rev,p.run,p.right,p.left⟩
def Rev.mul {F : Type u} (p q : Rev F) : Rev F :=
  ⟨(fun x => p.run (q.run x)), (fun x => q.rev (p.rev x)),
    (fun x => (congrArg q.rev (p.left (q.run x))).trans (q.left x)),
    (fun x => (congrArg p.run (q.right (p.rev x))).trans (p.right x))⟩

def Respects {F : Type u} (R : F → F → Prop) (p : F → F) : Prop :=
  ∀ {x y}, R x y → R (p x) (p y)

def CommutesMod {F : Type u} (R : F → F → Prop) (p q : Rev F) : Prop :=
  ∀ x, R (p.run (q.run x)) (q.run (p.run x))

structure RelLaw {F : Type u} (R : F → F → Prop) where
  refl : ∀ x, R x x
  symm : ∀ {x y}, R x y → R y x
  trans : ∀ {x y z}, R x y → R y z → R x z

theorem commutesMod_symm {F : Type u} {R : F → F → Prop} (hR : RelLaw R)
    {p q : Rev F} (h : CommutesMod R p q) : CommutesMod R q p :=
  fun x => hR.symm (h x)

theorem commutesMod_mul {F : Type u} {R : F → F → Prop} (hR : RelLaw R)
    {p q v : Rev F} (hp : Respects R p.run)
    (ha : CommutesMod R p v) (hb : CommutesMod R q v) : CommutesMod R (p.mul q) v :=
  fun x => hR.trans (hp (hb x)) (ha (q.run x))

theorem commutesMod_inv {F : Type u} {R : F → F → Prop} (hR : RelLaw R)
    {p q : Rev F} (hp : Respects R p.rev)
    (h : CommutesMod R p q) : CommutesMod R p.inv q :=
  fun x =>
    let a := hp (h (p.rev x))
    let b := cast (congrArg (fun v => R v (p.rev (q.run (p.run (p.rev x)))))
      (p.left (q.run (p.rev x)))) a
    let c := cast (congrArg (fun v => R (q.run (p.rev x)) (p.rev (q.run v))) (p.right x)) b
    hR.symm c

/-- Construction witnesses for the subgroup generated by two marks. -/
inductive Generated {F : Type u} (X S : Rev F) : Rev F → Prop where
  | one : Generated X S (Rev.one F)
  | first : Generated X S X
  | second : Generated X S S
  | inv (p) : Generated X S p → Generated X S p.inv
  | mul (p q) : Generated X S p → Generated X S q → Generated X S (p.mul q)

def BiRespects {F : Type u} (R : F → F → Prop) (p : Rev F) : Prop :=
  And (Respects R p.run) (Respects R p.rev)

theorem generated_respects {F : Type u} {R : F → F → Prop} {X S p : Rev F}
    (hX : BiRespects R X) (hS : BiRespects R S) (h : Generated X S p) : BiRespects R p :=
  Generated.rec (motive := fun q _ => BiRespects R q)
    ⟨(fun v => v), (fun v => v)⟩ hX hS
    (fun _ _ h => ⟨h.2,h.1⟩)
    (fun _ _ _ _ h₀ h₁ => ⟨(fun h => h₀.1 (h₁.1 h)), (fun h => h₁.2 (h₀.2 h))⟩) h

theorem generated_commutes_with {F : Type u} {R : F → F → Prop} {X S p q : Rev F}
    (hR : RelLaw R) (hX : BiRespects R X) (hS : BiRespects R S)
    (hXq : CommutesMod R X q) (hSq : CommutesMod R S q) (h : Generated X S p) :
    CommutesMod R p q :=
  Generated.rec (motive := fun p _ => CommutesMod R p q)
    (fun _ => hR.refl _) hXq hSq
    (fun _ hp ih => commutesMod_inv hR (generated_respects hX hS hp).2 ih)
    (fun _ _ hp _ ih₀ ih₁ => commutesMod_mul hR (generated_respects hX hS hp).1 ih₀ ih₁) h

theorem generated_commutes {F : Type u} {R : F → F → Prop} {X S p q : Rev F}
    (hR : RelLaw R) (hX : BiRespects R X) (hS : BiRespects R S)
    (hXS : CommutesMod R X S) (hp : Generated X S p) (hq : Generated X S q) :
    CommutesMod R p q :=
  generated_commutes_with hR hX hS
    (commutesMod_symm hR (generated_commutes_with hR hX hS
      (fun _ => hR.refl _) (commutesMod_symm hR hXS) hq))
    (commutesMod_symm hR (generated_commutes_with hR hX hS
      hXS (fun _ => hR.refl _) hq)) hp

def commutator {F : Type u} (p q : Rev F) : Rev F :=
  (p.mul q).mul (p.inv.mul q.inv)

theorem commutator_trivial_mod {F : Type u} {R : F → F → Prop}
    {p q : Rev F} (h : CommutesMod R p q) (x : F) :
    R ((commutator p q).run x) x :=
  let h₀ := h (p.rev (q.rev x))
  let h₁ : q.run (p.run (p.rev (q.rev x))) = x :=
    (congrArg q.run (p.right (q.rev x))).trans (q.right x)
  cast (congrArg (fun z => R ((commutator p q).run x) z) h₁) h₀

/-- Derived words are generated from literal commutators of generated
words by composition and inverse (and include the identity). -/
inductive Derived {F : Type u} (X S : Rev F) : Rev F → Prop where
  | one : Derived X S (Rev.one F)
  | comm (p q) : Generated X S p → Generated X S q → Derived X S (commutator p q)
  | inv (p) : Derived X S p → Derived X S p.inv
  | mul (p q) : Derived X S p → Derived X S q → Derived X S (p.mul q)

theorem derived_trivial_mod {F : Type u} {R : F → F → Prop} {X S p : Rev F}
    (hR : RelLaw R) (hX : BiRespects R X) (hS : BiRespects R S)
    (hXS : CommutesMod R X S) (h : Derived X S p) (x : F) : R (p.run x) x :=
  Derived.rec (motive := fun p _ => ∀ x, R (p.run x) x) hR.refl
    (fun _ _ hp hq => commutator_trivial_mod (generated_commutes hR hX hS hXS hp hq))
    (fun p _ ih x => hR.symm
      (cast (congrArg (fun z => R z (p.rev x)) (p.right x)) (ih (p.rev x))))
    (fun _ q _ _ ihp ihq x => hR.trans (ihp (q.run x)) (ihq x)) h x

#print axioms derived_trivial_mod


theorem Rev.inj {F : Type u} (p : Rev F) {x y : F}
    (h : p.run x = p.run y) : x=y :=
  (p.left x).symm.trans ((congrArg p.rev h).trans (p.left y))

def square {F : Type u} (A : Rev F) : F → F := fun x => A.run (A.run x)

theorem square_inj {F : Type u} (A : Rev F) {x y : F}
    (h : square A x = square A y) : x=y := A.inj (A.inj h)

theorem square_reversed_orbits {F : Type u} {A V : Rev F}
    (h : ∀ x, V.run (A.run x) = A.rev (V.run x)) :
    And (Respects (Orbit (square A)) V.run) (Respects (Orbit (square A)) V.rev) :=
  let s := square A
  let eqn : ∀ x, s (V.run (s x)) = V.run x := fun x =>
    (congrArg s ((h (A.run x)).trans (congrArg A.rev (h x)))).trans
      ((congrArg A.run (A.right (A.rev (V.run x)))).trans (A.right (V.run x)))
  let eqr : ∀ x, s (V.rev (s x)) = V.rev x := fun x =>
    let z := V.rev (s x)
    let e : s (V.run (s z)) = s x := (eqn z).trans (V.right (s x))
    let h₁ : V.run (s z) = x := square_inj A e
    (V.left (s z)).symm.trans (congrArg V.rev h₁)
  ⟨(fun h => orbit_neg eqn h), (fun h => orbit_neg eqr h)⟩

theorem square_commuted_orbits {F : Type u} {A V : Rev F}
    (h : ∀ x, V.run (A.run x) = A.run (V.run x)) :
    And (Respects (Orbit (square A)) V.run) (Respects (Orbit (square A)) V.rev) :=
  let s := square A
  let eqn : ∀ x, V.run (s x) = s (V.run x) :=
    fun x => (h (A.run x)).trans (congrArg A.run (h x))
  let eqr : ∀ x, V.rev (s x) = s (V.rev x) := fun x =>
    (congrArg V.rev ((congrArg s (V.right x)).symm.trans (eqn (V.rev x)).symm)).trans
      (V.left (s (V.rev x)))
  ⟨(fun h => orbit_pos eqn h),(fun h => orbit_pos eqr h)⟩

def rowRel {F : Type u} (s : F → F) (x y : Bool × F) : Prop :=
  And (x.1=y.1) (Orbit s x.2 y.2)

def rowLaw {F : Type u} (s : F → F) : RelLaw (rowRel s) :=
  ⟨(fun _ => ⟨rfl,Orbit.base⟩),
    (fun h => ⟨h.1.symm, orbit_symm h.2⟩),
    (fun h₀ h₁ => ⟨h₀.1.trans h₁.1, orbit_trans h₀.2 h₁.2⟩)⟩

def rowMap {F : Type u} (g : Bool → Bool) (p : Bool → F → F) : Bool × F → Bool × F :=
  fun x => (g x.1,p x.1 x.2)

theorem row_respects {F : Type u} (s : F → F) (g : Bool → Bool) (p : Bool → F → F)
    (hp : ∀ b, Respects (Orbit s) (p b)) : Respects (rowRel s) (rowMap g p) :=
  fun {x y} h => ⟨congrArg g h.1,
    cast (congrArg (fun b => Orbit s (p x.1 x.2) (p b y.2)) h.1) (hp x.1 h.2)⟩

def chooseRow {α : Type u} (l r : α) : Bool → α
  | false => l
  | true => r

def flipRow : Bool → Bool
  | false => true
  | true => false

def rowMark {F : Type u} (A B : Rev F) : Rev (Bool × F) :=
  ⟨rowMap (fun b => b) (chooseRow A.run B.run),
    rowMap (fun b => b) (chooseRow A.rev B.rev),
    (fun x => match x with
      | ⟨false,t⟩ => congrArg (fun y => (false,y)) (A.left t)
      | ⟨true,t⟩ => congrArg (fun y => (true,y)) (B.left t)),
    (fun x => match x with
      | ⟨false,t⟩ => congrArg (fun y => (false,y)) (A.right t)
      | ⟨true,t⟩ => congrArg (fun y => (true,y)) (B.right t))⟩

def switchMark {F : Type u} (V : Rev F) : Rev (Bool × F) :=
  ⟨rowMap flipRow (chooseRow (fun x => x) V.run),
    rowMap flipRow (chooseRow V.rev (fun x => x)),
    (fun x => match x with
      | ⟨false,_⟩ => rfl
      | ⟨true,t⟩ => congrArg (fun y => (true,y)) (V.left t)),
    (fun x => match x with
      | ⟨false,t⟩ => congrArg (fun y => (false,y)) (V.right t)
      | ⟨true,_⟩ => rfl)⟩

theorem row_mark_respects {F : Type u} (A B : Rev F) (hB : Or (B=A) (B=A.inv)) :
    BiRespects (rowRel (square A)) (rowMark A B) :=
  let a := square_commuted_orbits (A := A) (V := A) (fun _ => rfl)
  let b : And (Respects (Orbit (square A)) B.run) (Respects (Orbit (square A)) B.rev) :=
    Or.elim hB
      (fun h => cast (congrArg (fun Z : Rev F =>
         And (Respects (Orbit (square A)) Z.run) (Respects (Orbit (square A)) Z.rev)) h.symm) a)
      (fun h => cast (congrArg (fun Z : Rev F =>
         And (Respects (Orbit (square A)) Z.run) (Respects (Orbit (square A)) Z.rev)) h.symm)
         ⟨a.2,a.1⟩)
  ⟨row_respects _ _ _ (fun r => match r with | false => a.1 | true => b.1),
    row_respects _ _ _ (fun r => match r with | false => a.2 | true => b.2)⟩

theorem switch_respects {F : Type u} (A V : Rev F)
    (hv : And (Respects (Orbit (square A)) V.run) (Respects (Orbit (square A)) V.rev)) :
    BiRespects (rowRel (square A)) (switchMark V) :=
  ⟨row_respects _ _ _ (fun r => match r with | false => fun h => h | true => hv.1),
    row_respects _ _ _ (fun r => match r with | false => hv.2 | true => fun h => h)⟩

theorem signs_commute_mod {F : Type u} (A B V : Rev F) (hB : Or (B=A) (B=A.inv))
    (hVB : Or (∀ x, V.run (B.run x)=A.run (V.run x)) (∀ x, V.run (B.run x)=A.rev (V.run x))) :
    CommutesMod (rowRel (square A)) (rowMark A B) (switchMark V) :=
  let hsign : ∀ x, Orbit (square A) (A.rev x) (A.run x) := fun x =>
    cast (congrArg (Orbit (square A) (A.rev x)) (congrArg A.run (A.right x)))
      (Orbit.forward _ Orbit.base)
  let hleft : ∀ x, Orbit (square A) (B.run x) (A.run x) := fun x =>
    Or.elim hB
      (fun h => cast (congrArg (fun Z : Rev F => Orbit (square A) (Z.run x) (A.run x)) h.symm)
        Orbit.base)
      (fun h => cast (congrArg (fun Z : Rev F => Orbit (square A) (Z.run x) (A.run x)) h.symm)
        (hsign x))
  let hright : ∀ x, Orbit (square A) (A.run (V.run x)) (V.run (B.run x)) := fun x =>
    Or.elim hVB
      (fun h => cast (congrArg (Orbit (square A) (A.run (V.run x))) (h x).symm) Orbit.base)
      (fun h => cast (congrArg (Orbit (square A) (A.run (V.run x))) (h x).symm)
        (orbit_symm (hsign (V.run x))))
  fun p => match p with
    | ⟨false,x⟩ => ⟨rfl,hleft x⟩
    | ⟨true,x⟩ => ⟨rfl,hright x⟩

theorem switch_signs {F : Type u} {A B V : Rev F}
    (hB : Or (B=A) (B=A.inv))
    (hVB : Or (∀ x, V.run (B.run x)=A.run (V.run x)) (∀ x, V.run (B.run x)=A.rev (V.run x))) :
    Or (∀ x, V.run (A.run x)=A.run (V.run x)) (∀ x, V.run (A.run x)=A.rev (V.run x)) :=
  Or.elim hB
    (fun h => cast (congrArg (fun Z : Rev F =>
      Or (∀ x, V.run (Z.run x)=A.run (V.run x)) (∀ x, V.run (Z.run x)=A.rev (V.run x))) h) hVB)
    (fun h =>
      let h' := cast (congrArg (fun Z : Rev F =>
        Or (∀ x, V.run (Z.run x)=A.run (V.run x)) (∀ x, V.run (Z.run x)=A.rev (V.run x))) h) hVB
      Or.elim h'
        (fun hc => Or.inr (fun x =>
          (A.left (V.run (A.run x))).symm.trans
            ((congrArg A.rev (hc (A.run x)).symm).trans
              (congrArg (fun t => A.rev (V.run t)) (A.left x)))))
        (fun hc => Or.inl (fun x =>
          (A.right (V.run (A.run x))).symm.trans
            ((congrArg A.run (hc (A.run x)).symm).trans
              (congrArg (fun t => A.run (V.run t)) (A.left x))))))

/-- In the equal-or-inverse comparison branch, any derived word acts
within two-sided orbits of the square of the local map. This statement
is about actual point orbits, not the stronger equality of permutations
with one fixed power per row. It is enough for the transitivity step. -/
theorem derived_in_square_orbit {F : Type u} (A B V : Rev F)
    (hB : Or (B=A) (B=A.inv))
    (hVB : Or (∀ x, V.run (B.run x)=A.run (V.run x)) (∀ x, V.run (B.run x)=A.rev (V.run x)))
    {P : Rev (Bool × F)} (hP : Derived (rowMark A B) (switchMark V) P) (p : Bool × F) :
    rowRel (square A) (P.run p) p :=
  let hV := Or.elim (switch_signs hB hVB)
    (fun h => square_commuted_orbits h)
    (fun h => square_reversed_orbits h)
  derived_trivial_mod (rowLaw _) (row_mark_respects A B hB) (switch_respects A V hV)
    (signs_commute_mod A B V hB hVB) hP p

/-- The existential witness form stays in minimal Init. -/
inductive Transports {F : Type u} (X S : Rev F) (x y : F) : Prop where
  | witness (P : Rev F) : Derived X S P → P.run x = y → Transports X S x y

/-- If the derived words are transitive on just one row, the square
of A has a transitive two-sided orbit on the common fiber. -/
theorem square_orbits_transitive {F : Type u} (A B V : Rev F)
    (hB : Or (B=A) (B=A.inv))
    (hVB : Or (∀ x, V.run (B.run x)=A.run (V.run x)) (∀ x, V.run (B.run x)=A.rev (V.run x)))
    (ht : ∀ x y, Transports (rowMark A B) (switchMark V) (false,x) (false,y)) :
    ∀ x y, Orbit (square A) x y :=
  fun x y => Transports.rec (motive := fun _ => Orbit (square A) x y) (fun _ hp he =>
    let k := (derived_in_square_orbit A B V hB hVB hp (false,x)).2
    orbit_symm (cast (congrArg (fun z => Orbit (square A) z x) (congrArg Prod.snd he)) k)) (ht x y)

#print axioms derived_in_square_orbit
#print axioms square_orbits_transitive

/-- If the two comparisons are both equal, the actual two marks
commute, and a derived word fixes each point. -/
theorem both_equal_trivial {F : Type u} (A V : Rev F)
    (hVA : ∀ x, V.run (A.run x) = A.run (V.run x))
    {P : Rev (Bool × F)} (hP : Derived (rowMark A A) (switchMark V) P) (x : Bool × F) :
    P.run x = x :=
  let laws : RelLaw (fun p q : Bool × F => p=q) :=
    ⟨(fun _ => rfl), (fun h => h.symm), (fun h₀ h₁ => h₀.trans h₁)⟩
  let respectful : ∀ p : Rev (Bool × F), BiRespects (fun p q => p=q) p :=
    fun p => ⟨(fun h => congrArg p.run h), (fun h => congrArg p.rev h)⟩
  let commute : CommutesMod (fun p q => p=q) (rowMark A A) (switchMark V) :=
    fun p => match p with
      | ⟨false,_⟩ => rfl
      | ⟨true,t⟩ => congrArg (fun y => (false,y)) (hVA t).symm
  derived_trivial_mod laws (respectful _) (respectful _) commute hP x

/-- The only algebra needed by the affine endpoint; no group,
choice, finiteness, or decidable equality in the statements. -/
structure AffineLaw (F : Type u) where
  zero : F
  add : F → F → F
  zeroLeft : ∀ x, add zero x = x
  assoc : ∀ x y z, add (add x y) z = add x (add y z)
  comm : ∀ x y, add x y = add y x
  cancel : ∀ {x y z}, add x z = add y z → x = y

def AddMap {F : Type u} (L : AffineLaw F) (T : F → F) : Prop :=
  And (T L.zero = L.zero) (∀ x y, T (L.add x y) = L.add (T x) (T y))

def AffineForm {F : Type u} (L : AffineLaw F) (P T : F → F) (a : F) : Prop :=
  ∀ x, P x = L.add (T x) a

theorem compose_affine {F : Type u} {L : AffineLaw F} {P Q T U : F → F} {a b : F}
    (hp : AffineForm L P T a) (hq : AffineForm L Q U b) (hT : AddMap L T) :
    AffineForm L (fun x => P (Q x)) (fun x => T (U x)) (L.add (T b) a) :=
  fun x => ((hp (Q x)).trans
    (congrArg (fun y => L.add (T y) a) (hq x))).trans
    ((congrArg (fun y => L.add y a) (hT.2 (U x) b)).trans (L.assoc (T (U x)) (T b) a))

theorem linear_unique {F : Type u} {L : AffineLaw F} {T U : F → F} {a b : F}
    (hT : T L.zero = L.zero) (hU : U L.zero = L.zero)
    (h : ∀ x, L.add (T x) a = L.add (U x) b) :
    ∀ x, T x = U x :=
  let ha : L.add (T L.zero) a = a :=
    (congrArg (fun y => L.add y a) hT).trans (L.zeroLeft a)
  let hb : L.add (U L.zero) b = b :=
    (congrArg (fun y => L.add y b) hU).trans (L.zeroLeft b)
  let e : a=b := ha.symm.trans ((h L.zero).trans hb)
  fun x => L.cancel ((h x).trans (congrArg (L.add (U x)) e.symm))

theorem inverse_first_involution {F : Type u} {L : AffineLaw F} {A B : Rev F}
    {T : F → F} {a b : F} (hT : AddMap L T)
    (ha : AffineForm L A.run T a) (hb : AffineForm L B.run T b)
    (h : B = A.inv) : ∀ x, T (T x)=x :=
  let hId : AffineForm L (fun x => A.run (B.run x)) (fun x => x) L.zero := fun x =>
    let e₀ := congrArg (fun P : Rev F => A.run (P.run x)) h
    (e₀.trans (A.right x)).trans ((L.comm x L.zero).trans (L.zeroLeft x)).symm
  let hComp := compose_affine ha hb hT
  linear_unique ((congrArg T hT.1).trans hT.1) rfl
    (fun x => (hComp x).symm.trans (hId x))

theorem inverse_second_involution {F : Type u} {L : AffineLaw F} {A B V : Rev F}
    {T U : F → F} {a b v : F} (hT : AddMap L T) (hU : AddMap L U)
    (hTU : ∀ x, T (U x)=U (T x))
    (hUinj : ∀ {x y}, U x = U y → x=y)
    (ha : AffineForm L A.run T a) (hb : AffineForm L B.run T b)
    (hv : AffineForm L V.run U v)
    (h : ∀ x, V.run (B.run x) = A.rev (V.run x)) :
    ∀ x, T (T x) = x :=
  let hComp := compose_affine ha (compose_affine hv hb hU) hT
  let hOut : ∀ x, T (U (T x)) = U x :=
    linear_unique ((congrArg T ((congrArg U hT.1).trans hU.1)).trans hT.1) hU.1
      (fun x => (hComp x).symm.trans ((congrArg A.run (h x)).trans
        ((A.right (V.run x)).trans (hv x))))
  fun x => hUinj ((hTU (T x)).symm.trans (hOut x))

/-- Strong form of the algebraic order-two reduction: both signed
comparisons plus derived transitivity force identity linear part.
No oddness, finiteness, or nontriviality hypothesis is needed. -/
theorem linear_trivial_of_signed_derived_transitivity {F : Type u} (L : AffineLaw F)
    (A B V : Rev F) (T U : F → F) (a b v : F)
    (hT : AddMap L T) (hU : AddMap L U) (hTU : ∀ x, T (U x) = U (T x))
    (hUinj : ∀ {x y}, U x = U y → x=y)
    (ha : AffineForm L A.run T a) (hb : AffineForm L B.run T b)
    (hv : AffineForm L V.run U v)
    (hB : Or (B=A) (B=A.inv))
    (hVB : Or (∀ x, V.run (B.run x)=A.run (V.run x)) (∀ x, V.run (B.run x)=A.rev (V.run x)))
    (ht : ∀ x y, Transports (rowMark A B) (switchMark V) (false,x) (false,y)) :
    ∀ x, T x = x :=
  let transport : ∀ x, Orbit (square A) L.zero x := square_orbits_transitive A B V hB hVB ht L.zero
  let f := fun x => L.add (T x) a
  let eqSquare : ∀ x, square A x = f (f x) :=
    fun x => (ha (A.run x)).trans (congrArg f (ha x))
  let reach : ∀ x, Orbit (fun y => f (f y)) L.zero x := fun x =>
    Orbit.rec (motive := fun z _ => Orbit (fun y => f (f y)) L.zero z) Orbit.base
      (fun z _ h => cast (congrArg (Orbit (fun y => f (f y)) L.zero) (eqSquare z).symm)
        (Orbit.forward z h))
      (fun z _ h => Orbit.backward z
        (cast (congrArg (Orbit (fun y => f (f y)) L.zero) (eqSquare z)) h)) (transport x)
  let useInv : (∀ x, T (T x)=x) → (∀ x, T x=x) := fun sq =>
    affine_involution_of_reachable_square L.zero a L.add T L.assoc L.comm L.cancel
      hT.1 hT.2 sq reach
  Or.elim hB
    (fun he => Or.elim hVB
      (fun hc x =>
        let hVA := cast (congrArg (fun Z : Rev F => ∀ x, V.run (Z.run x) = A.run (V.run x)) he) hc
        let ht' := cast (congrArg (fun Z : Rev F => ∀ x y,
          Transports (rowMark A Z) (switchMark V) (false,x) (false,y)) he) ht
        Transports.rec (motive := fun _ => T x=x)
          (fun _ hp hq => congrArg Prod.snd ((both_equal_trivial A V hVA hp (false,T x)).symm.trans hq))
          (ht' (T x) x))
      (fun hi => useInv (inverse_second_involution hT hU hTU hUinj ha hb hv hi)))
    (fun hi => useInv (inverse_first_involution hT ha hb hi))

#print axioms linear_trivial_of_signed_derived_transitivity
end OrderTwoRecover
