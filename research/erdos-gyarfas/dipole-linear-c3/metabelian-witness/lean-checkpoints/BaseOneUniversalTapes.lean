import BaseOneCoefficient
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Data.List.Nodup

namespace BaseOneTape

universe u v

inductive Label
  | id
  | a
  | b
deriving DecidableEq

abbrev Vertex (F : Type u) := Bool × F

/-- false denotes the left shore; true denotes the right shore.
The two reverse-coordinate functions are actual inverse maps when
constructed from reversible marks. -/
structure Transitions (F : Type u) where
  forwardA : F → F
  backwardA : F → F
  forwardB : F → F
  backwardB : F → F

def value {F : Type u} (K : Transitions F) : Bool → Label → F → F
  | _, .id, x => x
  | false, .a, x => K.forwardA x
  | true, .a, x => K.backwardA x
  | false, .b, x => K.forwardB x
  | true, .b, x => K.backwardB x

def step {F : Type u} (K : Transitions F) (l : Label) (p : Vertex F) : Vertex F :=
  (!p.1,value K p.1 l p.2)

def finish {F : Type u} (K : Transitions F) : List Label → Vertex F → Vertex F
  | [], p => p
  | l :: w, p => finish K w (step K l p)

/-- The full list of proper positions; the final return is not included. -/
def proper {F : Type u} (K : Transitions F) : List Label → Vertex F → List (Vertex F)
  | [], _ => []
  | l :: w, p => p :: proper K w (step K l p)

def scalarTransitions {R : Type u} [Ring R] (t ti s si a b : R) : Transitions R :=
  ⟨fun x => t*x+a, fun x => ti*(x-a), fun x => s*x+b, fun x => si*(x-b)⟩
def word1 : List Label := [.b,.id,.a,.id,.a,.b,.id,.a,.id,.b,.a,.id,.b,.a,.b,.a,.id,.b,.a,.id,.a,.id,.b,.a,.id,.b,.a,.b,.id,.a,.b,.a]
private def q1T {R : Type u} [CommRing R] (t ti s si x a b : R) : R :=
  a * (s*si^2*ti*(s^3*si^3*t^4*ti^4 + s^3*si^3*t^3*ti^4 + s^3*si^3*t^3*ti^3 + s^3*si^3*t^2*ti^3 + s^3*si^3*t^2*ti^2 + s^3*si^3*t*ti^2 + s^3*si^3*t*ti + s^3*si^3*ti + s^3*si^3 - s^3*si^2*t^3*ti^4 - s^3*si^2*t^2*ti^3 - s^3*si^2*t*ti^2 - s^3*si^2*ti + s^3*si*t^2*ti^3 + s^3*si*t*ti^2 + s^3*si*ti - s^2*si*t^2*ti^3 - s^2*si*t*ti^2 - s^2*si*ti - s*si*t^2*ti^2 - s*si*t*ti - s*si + s*t*ti + s*ti + s - ti)) +
  b * (s*si^2*(s^3*si^3*t^5*ti^5 + s^3*si^3*t^4*ti^4 - s^3*si^3*t^3*ti^5 + s^3*si^3*t^3*ti^3 - s^3*si^3*t^2*ti^4 + s^3*si^3*t^2*ti^2 - s^3*si^3*t*ti^3 + s^3*si^3*t*ti - s^3*si^3*ti^2 + s^3*si^3 - s^3*si^2*t^3*ti^4 - s^3*si^2*t^2*ti^3 - s^3*si^2*t*ti^2 - s^3*si^2*ti + s^2*si*t^2*ti^4 + s^2*si*t*ti^3 + s^2*si*ti^2 + s*si*t^2*ti^3 - s*si*t^2*ti^2 + s*si*t*ti^2 - s*si*t*ti + s*si*ti - s*si + ti^2 - ti)) +
  x * (s^5*si^5*(t*ti + 1)*(t^2*ti^2 - t*ti + 1)*(t^2*ti^2 + t*ti + 1))
private def q1S {R : Type u} [CommRing R] (_t ti s si x a b : R) : R :=
  a * (ti*(s^3*si^4*ti + s^3*si^4 - s^3*si^3*ti + s^3*si^2*ti + s^2*si^3*ti + s^2*si^3 - 2*s^2*si^2*ti + s^2*si*ti + s*si^2*ti - s*si*ti + s*si + s*ti + 1)) +
  b * (-s^3*si^4*ti^2 + s^3*si^4 - s^3*si^3*ti - s^2*si^3*ti^2 + s^2*si^3 + s^2*si^2*ti^2 - s^2*si^2*ti - s*si^2*ti^2 + s*si^2*ti + s*si*ti^2 - s*si*ti - ti) +
  x * (s^4*si^4 + s^3*si^3 + s^2*si^2 + s*si + 1)
def word2 : List Label := [.a,.id,.a,.id,.a,.b,.id,.a,.b,.a,.id,.a,.id,.b,.a,.id,.b,.id,.a,.b,.a,.id,.b,.a,.id,.a,.id,.b,.id,.a,.b,.id]
private def q2T {R : Type u} [CommRing R] (t ti s si x a b : R) : R :=
  a * (s^2*si^2*ti*(s^2*si^2*t^4*ti^4 + s^2*si^2*t^3*ti^4 + s^2*si^2*t^3*ti^3 + s^2*si^2*t^2*ti^4 + s^2*si^2*t^2*ti^3 + s^2*si^2*t^2*ti^2 + s^2*si^2*t*ti^3 + s^2*si^2*t*ti^2 + s^2*si^2*t*ti + s^2*si^2*ti^2 + s^2*si^2*ti + s^2*si^2 - s^2*si*t^2*ti^4 - s^2*si*t*ti^3 - s^2*si*ti^2 - s*si*t^2*ti^3 - s*si*t^2*ti^2 - s*si*t*ti^2 - s*si*t*ti - s*si*ti - s*si + s*t*ti + s + ti)) +
  b * (-s^2*si^2*(s^2*si^2*t^2*ti^5 + s^2*si^2*t*ti^4 + s^2*si^2*ti^3 - s*si*t^2*ti^4 + s*si*t^2*ti^2 - s*si*t*ti^3 + s*si*t*ti - s*si*ti^2 + s*si - t*ti^2 + ti^2 - ti)) +
  x * (s^4*si^4*(t*ti + 1)*(t^2*ti^2 - t*ti + 1)*(t^2*ti^2 + t*ti + 1))
private def q2S {R : Type u} [CommRing R] (_t ti s si x a b : R) : R :=
  a * (s*ti*(s^2*si^3*ti^2 + s^2*si^3*ti + s^2*si^3 - s^2*si^2*ti^2 + s*si^2*ti^2 - s*si*ti^2 + s*si + si*ti^2 + si*ti + 1)) +
  b * (-s^3*si^3*ti^3 - s^2*si^2*ti^3 + s^2*si^2*ti^2 - s^2*si^2 - s*si*ti^3 + s*si*ti - s*si - 1) +
  x * ((s*si + 1)*(s^2*si^2 + 1))


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem word1_scalar_closed {R : Type u} [CommRing R] (t ti s si a b x : R)
    (hT : t*ti=1) (hS : s*si=1) :
    finish (scalarTransitions t ti s si a b) word1 (false,x)=(false,x) := by
  apply Prod.ext
  · rfl
  · have h :
        (finish (scalarTransitions t ti s si a b) word1 (false,x)).2-x =
          q1T t ti s si x a b*(t*ti-1)+q1S t ti s si x a b*(s*si-1) := by
      simp only [finish, word1, step, value, scalarTransitions, q1T,q1S,
        Bool.not_false,Bool.not_true]
      ring
    rw [hT,hS,sub_self,mul_zero,mul_zero,add_zero] at h
    exact sub_eq_zero.mp h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem word2_scalar_closed {R : Type u} [CommRing R] (t ti s si a b x : R)
    (hT : t*ti=1) (hS : s*si=1) :
    finish (scalarTransitions t ti s si a b) word2 (false,x)=(false,x) := by
  apply Prod.ext
  · rfl
  · have h :
        (finish (scalarTransitions t ti s si a b) word2 (false,x)).2-x =
          q2T t ti s si x a b*(t*ti-1)+q2S t ti s si x a b*(s*si-1) := by
      simp only [finish, word2, step, value, scalarTransitions, q2T,q2S,
        Bool.not_false,Bool.not_true]
      ring
    rw [hT,hS,sub_self,mul_zero,mul_zero,add_zero] at h
    exact sub_eq_zero.mp h

def mapVertex {F : Type u} {P : Type v} (q : F → P) (p : Vertex F) : Vertex P :=
  (p.1,q p.2)

def Intertwines {F : Type u} {P : Type v}
    (M : Transitions F) (N : Transitions P) (q : F → P) : Prop :=
  ∀ l p, mapVertex q (step M l p)=step N l (mapVertex q p)

theorem finish_map {F : Type u} {P : Type v} {M : Transitions F} {N : Transitions P}
    {q : F → P} (h : Intertwines M N q) (w : List Label) (p : Vertex F) :
    mapVertex q (finish M w p)=finish N w (mapVertex q p) := by
  induction w generalizing p with
  | nil => rfl
  | cons l w ih => simpa only [finish,h l p] using ih (step M l p)

theorem proper_map {F : Type u} {P : Type v} {M : Transitions F} {N : Transitions P}
    {q : F → P} (h : Intertwines M N q) (w : List Label) (p : Vertex F) :
    (proper M w p).map (mapVertex q)=proper N w (mapVertex q p) := by
  induction w generalizing p with
  | nil => rfl
  | cons l w ih =>
    simp only [proper,List.map_cons,ih,h l p]

theorem length_proper {F : Type u} (M : Transitions F) (w : List Label) (p : Vertex F) :
    (proper M w p).length=w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons l w ih => simp only [proper,List.length_cons,ih]

/-- Every edge is the literal traversal of one of the three labels.
The source list excludes the terminal vertex. -/
inductive Walk {F : Type u} (M : Transitions F) : Vertex F → List (Vertex F) → Vertex F → Prop
  | nil (p) : Walk M p [] p
  | next (l p xs r) : Walk M (step M l p) xs r → Walk M p (p::xs) r

theorem walk_trace {F : Type u} (M : Transitions F) (w : List Label) (p : Vertex F) :
    Walk M p (proper M w p) (finish M w p) := by
  induction w generalizing p with
  | nil => exact .nil p
  | cons l w ih => exact .next l p _ _ (ih (step M l p))

def HasCycle {F : Type u} (M : Transitions F) (n : Nat) : Prop :=
  ∃ p xs, xs.length=n ∧ xs.Nodup ∧ Walk M p xs p

/-- A simple proper trace below and a universal return above gives
a literal simple cyclic walk above. No split or injective section
of the projection is needed. -/
theorem simple_trace_lifts {F : Type u} {P : Type v} {M : Transitions F} {N : Transitions P}
    {q : F → P} (hq : Function.Surjective q) (h : Intertwines M N q)
    (w : List Label) (y : P)
    (hclose : ∀ x : F, finish M w (false,x)=(false,x))
    (hsimple : (proper N w (false,y)).Nodup) :
    HasCycle M w.length := by
  obtain ⟨x,hx⟩ := hq y
  let p : Vertex F := (false,x)
  have hqv : mapVertex q p=(false,y) := Prod.ext rfl hx
  have hmap : ((proper M w p).map (mapVertex q)).Nodup := by
    rw [proper_map h, hqv]
    exact hsimple
  have hw := walk_trace M w p
  rw [hclose x] at hw
  exact ⟨p,proper M w p,length_proper M w p,hmap.of_map _,hw⟩

#print axioms word1_scalar_closed
#print axioms word2_scalar_closed
#print axioms simple_trace_lifts
end BaseOneTape

namespace BaseOneTape

open OrderTwoRecover BaseOneCoefficient
universe u v

def reversibleTransitions {F : Type u} (A B : Rev F) : Transitions F :=
  ⟨A.run,A.rev,B.run,B.rev⟩

/-- A literal edge of the original three perfect matchings. -/
inductive MarkedEdge {F : Type u} (A B : Rev F) : Vertex F → Vertex F → Prop
  | id (x) : MarkedEdge A B (false,x) (true,x)
  | a (x) : MarkedEdge A B (false,x) (true,A.run x)
  | b (x) : MarkedEdge A B (false,x) (true,B.run x)
  | symm {p q} : MarkedEdge A B p q → MarkedEdge A B q p

theorem step_marked_edge {F : Type u} (A B : Rev F) (l : Label) (p : Vertex F) :
    MarkedEdge A B p (step (reversibleTransitions A B) l p) := by
  rcases p with ⟨w,x⟩
  cases w <;> cases l
  · exact .id x
  · exact .a x
  · exact .b x
  · exact .symm (.id x)
  · exact cast (congrArg (fun y => MarkedEdge A B (true,y) (false,A.rev x)) (A.right x))
      (MarkedEdge.symm (.a (A.rev x)))
  · exact cast (congrArg (fun y => MarkedEdge A B (true,y) (false,B.rev x)) (B.right x))
      (MarkedEdge.symm (.b (B.rev x)))

inductive GraphWalk {F : Type u} (A B : Rev F) : Vertex F → List (Vertex F) → Vertex F → Prop
  | nil (p) : GraphWalk A B p [] p
  | next {p q r xs} : MarkedEdge A B p q → GraphWalk A B q xs r →
      GraphWalk A B p (p::xs) r

theorem marked_walk_of_labels {F : Type u} (A B : Rev F) {p q : Vertex F}
    {xs : List (Vertex F)} (h : Walk (reversibleTransitions A B) p xs q) :
    GraphWalk A B p xs q := by
  induction h with
  | nil p => exact .nil p
  | next l p _ _ _ ih => exact .next (step_marked_edge A B l p) ih

def HasMarkedCycle {F : Type u} (A B : Rev F) (n : Nat) : Prop :=
  ∃ p xs, xs.length=n ∧ xs.Nodup ∧ GraphWalk A B p xs p

theorem marked_cycle_of_labels {F : Type u} (A B : Rev F) {n : Nat}
    (h : HasCycle (reversibleTransitions A B) n) : HasMarkedCycle A B n := by
  obtain ⟨p,xs,hn,hN,hw⟩ := h
  exact ⟨p,xs,hn,hN,marked_walk_of_labels A B hw⟩

/-- Forward equivariance for two reversible marks already implies
reverse equivariance, without injectivity of the projection. -/
theorem reversible_intertwines {F : Type u} {P : Type v}
    (A B : Rev F) (A' B' : Rev P) (q : F → P)
    (ha : ∀ x, q (A.run x)=A'.run (q x))
    (hb : ∀ x, q (B.run x)=B'.run (q x)) :
    Intertwines (reversibleTransitions A B) (reversibleTransitions A' B') q := by
  have hai : ∀ x, q (A.rev x)=A'.rev (q x) := fun x => A'.inj
    ((ha (A.rev x)).symm.trans ((congrArg q (A.right x)).trans (A'.right (q x)).symm))
  have hbi : ∀ x, q (B.rev x)=B'.rev (q x) := fun x => B'.inj
    ((hb (B.rev x)).symm.trans ((congrArg q (B.right x)).trans (B'.right (q x)).symm))
  rintro l ⟨w,x⟩
  cases w <;> cases l
  · rfl
  · exact Prod.ext rfl (ha x)
  · exact Prod.ext rfl (hb x)
  · rfl
  · exact Prod.ext rfl (hai x)
  · exact Prod.ext rfl (hbi x)

section Affine

variable {F : Type u} [AddCommGroup F]
variable (T S : AddAut F) [Fact (Commute T S)]

local notation "R" => Coeff T S
local notation "V" => R × R × R

private def diag (r : R) : V := (r,r,r)

/-- Evaluate the three ordinary ring coefficients on the starting
point and two original translations. This does not assume the
fiber is cyclic as a module. -/
def tripleEval (x a b : F) : V →+ F where
  toFun r := r.1.val x + r.2.1.val a + r.2.2.val b
  map_zero' := by
    change (0 : F)+0+0=0
    simp
  map_add' r q := by
    change (r.1.val x+q.1.val x)+(r.2.1.val a+q.2.1.val a)+(r.2.2.val b+q.2.2.val b) =
      (r.1.val x+r.2.1.val a+r.2.2.val b)+(q.1.val x+q.2.1.val a+q.2.2.val b)
    abel

theorem triple_mul (x a b : F) (d : R) (r : V) :
    tripleEval T S x a b (diag T S d*r) = d.val (tripleEval T S x a b r) := by
  change d.val (r.1.val x)+d.val (r.2.1.val a)+d.val (r.2.2.val b) =
    d.val (r.1.val x+r.2.1.val a+r.2.2.val b)
  rw [map_add,map_add]

omit [Fact (Commute T S)] in
private theorem triple_start (x a b : F) :
    tripleEval T S x a b (1,0,0)=x := by
  change x+0+0=x
  simp

omit [Fact (Commute T S)] in
private theorem triple_a (x a b : F) :
    tripleEval T S x a b (0,1,0)=a := by
  change 0+a+0=a
  simp

omit [Fact (Commute T S)] in
private theorem triple_b (x a b : F) :
    tripleEval T S x a b (0,0,1)=b := by
  change 0+0+b=b
  simp

private theorem inverse_form (A : Rev F) (U : AddAut F) (a : F)
    (hA : ∀ x, A.run x=U x+a) (y : F) :
    A.rev y=U.symm (y-a) := by
  apply A.inj
  rw [A.right,hA,U.apply_symm_apply,sub_add_cancel]

private def formalTransitions : Transitions V :=
  scalarTransitions (diag T S (t T S)) (diag T S (ti T S))
    (diag T S (s T S)) (diag T S (si T S)) (0,1,0) (0,0,1)

private theorem formal_intertwines (A B : Rev F) (x a b : F)
    (ha : ∀ y, A.run y=T y+a) (hb : ∀ y, B.run y=S y+b) :
    Intertwines (formalTransitions T S) (reversibleTransitions A B) (tripleEval T S x a b) := by
  let ev := tripleEval T S x a b
  have hA : ∀ r : V, ev ((diag T S (t T S))*r+(0,1,0))=A.run (ev r) := by
    intro r
    rw [map_add,triple_mul,triple_a]
    exact (ha (ev r)).symm
  have hB : ∀ r : V, ev ((diag T S (s T S))*r+(0,0,1))=B.run (ev r) := by
    intro r
    rw [map_add,triple_mul,triple_b]
    exact (hb (ev r)).symm
  have hAi : ∀ r : V, ev ((diag T S (ti T S))*(r-(0,1,0)))=A.rev (ev r) := by
    intro r
    rw [triple_mul,map_sub,triple_a]
    exact (inverse_form A T a ha (ev r)).symm
  have hBi : ∀ r : V, ev ((diag T S (si T S))*(r-(0,0,1)))=B.rev (ev r) := by
    intro r
    rw [triple_mul,map_sub,triple_b]
    exact (inverse_form B S b hb (ev r)).symm
  rintro l ⟨side,r⟩
  cases side <;> cases l
  · rfl
  · exact Prod.ext rfl (hA r)
  · exact Prod.ext rfl (hB r)
  · rfl
  · exact Prod.ext rfl (hAi r)
  · exact Prod.ext rfl (hBi r)

def UniversallyClosed (w : List Label) : Prop :=
  ∀ (K : Type u) [CommRing K] (t ti s si a b x : K), t*ti=1 → s*si=1 →
    finish (scalarTransitions t ti s si a b) w (false,x)=(false,x)

/-- Universally closed scalar words are closed on arbitrary affine
fibers with commuting additive linear parts, not just finite or
derived-transitive fibers. -/
theorem universal_on_affine (A B : Rev F) (a b x : F)
    (ha : ∀ y, A.run y=T y+a) (hb : ∀ y, B.run y=S y+b)
    (w : List Label) (hw : UniversallyClosed.{u} w) :
    finish (reversibleTransitions A B) w (false,x)=(false,x) := by
  have hT : t T S * ti T S=1 :=
    Subtype.ext (AddMonoidHom.ext fun y => T.apply_symm_apply y)
  have hS : s T S * si T S=1 :=
    Subtype.ext (AddMonoidHom.ext fun y => S.apply_symm_apply y)
  have hTd : diag T S (t T S)*diag T S (ti T S)=1 :=
    Prod.ext hT (Prod.ext hT hT)
  have hSd : diag T S (s T S)*diag T S (si T S)=1 :=
    Prod.ext hS (Prod.ext hS hS)
  have hF : finish (formalTransitions T S) w (false,(1,0,0))=(false,(1,0,0)) :=
    hw V _ _ _ _ _ _ _ hTd hSd
  have h := finish_map (formal_intertwines T S A B x a b ha hb) w (false,(1,0,0))
  rw [hF] at h
  change (false,tripleEval T S x a b (1,0,0)) =
    finish (reversibleTransitions A B) w (false,tripleEval T S x a b (1,0,0)) at h
  rw [triple_start] at h
  exact h.symm

theorem word1_affine_closed (A B : Rev F) (a b x : F)
    (ha : ∀ y, A.run y=T y+a) (hb : ∀ y, B.run y=S y+b) :
    finish (reversibleTransitions A B) word1 (false,x)=(false,x) :=
  universal_on_affine T S A B a b x ha hb _ (fun _ _ => word1_scalar_closed)

theorem word2_affine_closed (A B : Rev F) (a b x : F)
    (ha : ∀ y, A.run y=T y+a) (hb : ∀ y, B.run y=S y+b) :
    finish (reversibleTransitions A B) word2 (false,x)=(false,x) :=
  universal_on_affine T S A B a b x ha hb _ (fun _ _ => word2_scalar_closed)

end Affine

#print axioms step_marked_edge
#print axioms reversible_intertwines
#print axioms word1_affine_closed
#print axioms word2_affine_closed
end BaseOneTape

namespace BaseOneTape

open OrderTwoRecover BaseOneCoefficient BaseOneResidue
universe u v

section Product

variable {F : Type u} [AddCommGroup F]

private def revProd {P : Type u} {Q : Type v} (A : Rev P) (B : Rev Q) : Rev (P × Q) :=
  ⟨fun x => (A.run x.1,B.run x.2),fun x => (A.rev x.1,B.rev x.2),
    fun x => Prod.ext (A.left x.1) (B.left x.2), fun x => Prod.ext (A.right x.1) (B.right x.2)⟩

private def fieldAffine {K : Type u} [Field K] (t a : K) (ht : t ≠ 0) : Rev K :=
  ⟨fun x => t*x+a,fun x => t⁻¹*(x-a),
    by intro x; simp only [add_sub_cancel_right,← mul_assoc,inv_mul_cancel₀ ht,one_mul],
    by intro x; simp only [← mul_assoc,mul_inv_cancel₀ ht,one_mul,sub_add_cancel]⟩

variable (T S : AddAut F) [Fact (Commute T S)]
variable (D : ThreeResidues (t T S) (s T S))

noncomputable def normalizedA
    (hm : D.reduce 1 (t T S) ≠ 0) (hn : D.reduce 2 (t T S) ≠ 0) :
    Rev D.Product := by
  letI := D.residueField 0
  letI := D.residueField 1
  letI := D.residueField 2
  exact revProd (fieldAffine 1 1 one_ne_zero)
    (revProd (fieldAffine (D.reduce 1 (t T S)) 0 hm) (fieldAffine (D.reduce 2 (t T S)) 1 hn))

noncomputable def normalizedB
    (hl : D.reduce 0 (s T S) ≠ 0) (hn : D.reduce 2 (t T S) ≠ 0) :
    Rev D.Product := by
  letI := D.residueField 0
  letI := D.residueField 1
  letI := D.residueField 2
  exact revProd (fieldAffine (D.reduce 0 (s T S)) 0 hl)
    (revProd (fieldAffine 1 1 one_ne_zero) (fieldAffine (D.reduce 2 (t T S)) 0 hn))

theorem product_intertwines (A B : Rev F) (C : FiberProductCore T S A B D)
    (hl : D.reduce 0 (s T S) ≠ 0) (hm : D.reduce 1 (t T S) ≠ 0) (hn : D.reduce 2 (t T S) ≠ 0) :
    Intertwines (reversibleTransitions A B)
      (reversibleTransitions (normalizedA T S D hm hn) (normalizedB T S D hl hn)) C.project := by
  apply reversible_intertwines
  · intro x
    simpa [normalizedA, revProd, fieldAffine] using C.left x
  · intro x
    simpa [normalizedB, revProd, fieldAffine] using C.right x

/-- If either published tape has a collision-free proper trace on
the actual normalized product of residue fields, it lifts to a
literal simple C32 of the original affine marked graph. The simple
downstairs trace is a premise, not the unformalized catalogue. -/
theorem normalized_word_lifts_as_c32 (A B : Rev F) (a b : F)
    (ha : ∀ x, A.run x=T x+a) (hb : ∀ x, B.run x=S x+b)
    (C : FiberProductCore T S A B D)
    (hl : D.reduce 0 (s T S) ≠ 0) (hm : D.reduce 1 (t T S) ≠ 0) (hn : D.reduce 2 (t T S) ≠ 0)
    (w : List Label) (hw : w=word1 ∨ w=word2) (y : D.Product)
    (hsimple : (proper
      (reversibleTransitions (normalizedA T S D hm hn) (normalizedB T S D hl hn)) w (false,y)).Nodup) :
    HasMarkedCycle A B 32 := by
  have hlen : w.length=32 := by rcases hw with rfl|rfl <;> rfl
  have hclosed : ∀ x, finish (reversibleTransitions A B) w (false,x)=(false,x) := by
    rcases hw with rfl|rfl
    · intro x; exact word1_affine_closed T S A B a b x ha hb
    · intro x; exact word2_affine_closed T S A B a b x ha hb
  have hL := simple_trace_lifts C.surjective (product_intertwines T S D A B C hl hm hn)
    w y hclosed hsimple
  exact hlen ▸ marked_cycle_of_labels A B hL

end Product

#print axioms product_intertwines
#print axioms normalized_word_lifts_as_c32
end BaseOneTape
