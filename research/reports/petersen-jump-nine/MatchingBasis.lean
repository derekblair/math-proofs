import Lean
namespace LocalMatching

inductive Reach {A : Type} (E : A → A → Prop) (x : A) : A → Prop
  | refl : Reach E x x
  | tail {y z} : Reach E x y → E y z → Reach E x z

theorem Reach.trans {A : Type} {E : A → A → Prop} {x y z : A}
    (h : Reach E x y) (k : Reach E y z) : Reach E x z := by
  induction k with
  | refl => exact h
  | tail _ e ih => exact .tail ih e

inductive Port (A : Type) where
  | keep : A → Port A
  | left : Port A
  | right : Port A

inductive Old {A : Type} (R : A → A → Prop) (s t : A) : Port A → Port A → Prop
  | retained {x y} : R x y → Old R s t (.keep x) (.keep y)
  | enterL : Old R s t (.keep s) .left
  | exitL : Old R s t .left (.keep s)
  | enterR : Old R s t (.keep t) .right
  | exitR : Old R s t .right (.keep t)
  | acrossLR : Old R s t .left .right
  | acrossRL : Old R s t .right .left

def New {A : Type} (R : A → A → Prop) (s t x y : A) : Prop :=
  R x y ∨ (x = s ∧ y = t) ∨ (x = t ∧ y = s)

def project {A : Type} (s t : A) : Port A → A
  | .keep x => x
  | .left => s
  | .right => t

theorem projectReach {A : Type} {R : A → A → Prop} {s t : A} {x y : Port A}
    (h : Reach (Old R s t) x y) :
    Reach (New R s t) (project s t x) (project s t y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    cases e with
    | retained r => exact .tail ih (Or.inl r)
    | enterL => exact ih
    | exitL => exact ih
    | enterR => exact ih
    | exitR => exact ih
    | acrossLR => exact .tail ih (Or.inr (Or.inl ⟨rfl,rfl⟩))
    | acrossRL => exact .tail ih (Or.inr (Or.inr ⟨rfl,rfl⟩))

theorem liftReach {A : Type} {R : A → A → Prop} {s t x y : A}
    (h : Reach (New R s t) x y) :
    Reach (Old R s t) (.keep x) (.keep y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    rcases e with r | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .tail ih (.retained r)
    · exact .tail (.tail (.tail ih .enterL) .acrossLR) .exitR
    · exact .tail (.tail (.tail ih .enterR) .acrossRL) .exitL

theorem contractCommonPair {A : Type} {R : A → A → Prop} {s t r : A} :
    (∀ x, Reach (Old R s t) (.keep r) x) ↔ (∀ x, Reach (New R s t) r x) := by
  constructor
  · intro h x
    exact projectReach (h (.keep x))
  · intro h x
    cases x with
    | keep a => exact liftReach (h a)
    | left => exact .tail (liftReach (h s)) .enterL
    | right => exact .tail (liftReach (h t)) .enterR

#print axioms contractCommonPair
end LocalMatching

namespace LocalMatching

theorem closedReach {A : Type} {E : A → A → Prop} {S : A → Prop} {x y : A}
    (h : Reach E x y) (base : S x) (step : ∀ a b, S a → E a b → S b) : S y := by
  induction h with
  | refl => exact base
  | tail _ e ih => exact step _ _ ih e

theorem isolatedPair_notConnected {A : Type} {E : Port A → Port A → Prop} {r : A}
    (noExit : ∀ a b : A, ¬ E (.keep a) .left ∧ ¬ E (.keep b) .right) :
    ¬ (∀ x, Reach E (.keep r) x) := by
  intro h
  let keep : Port A → Prop := fun x => match x with
    | .keep _ => True
    | _ => False
  have closed : ∀ a b, keep a → E a b → keep b := by
    intro a b ha he
    cases a with
    | left => exact False.elim ha
    | right => exact False.elim ha
    | keep x =>
      cases b with
      | keep y => trivial
      | left => exact (noExit x x).1 he
      | right => exact (noExit x x).2 he
  exact closedReach (S := keep) (h .left) True.intro closed

def mark {n : Nat} (E : Fin n → Fin n → Bool) (r : Fin n) : Nat → Fin n → Bool
  | 0, x => x == r
  | k+1, x => mark E r k x || decide (∃ z : Fin n, mark E r k z = true ∧ E z x = true)

theorem markSound {n : Nat} {E : Fin n → Fin n → Bool} {r x : Fin n}
    (k : Nat) (h : mark E r k x = true) : Reach (fun a b => E a b = true) r x := by
  induction k generalizing x with
  | zero =>
    have he : x = r := by simpa [mark] using h
    subst x
    exact .refl
  | succ k ih =>
    simp only [mark, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨z,hz,he⟩
    · exact ih h
    · exact .tail (ih hz) he

theorem markRoot {n : Nat} (E : Fin n → Fin n → Bool) (r : Fin n) (k : Nat) :
    mark E r k r = true := by
  induction k with
  | zero => simp [mark]
  | succ k ih => simp [mark, ih]

theorem exactMark {n : Nat} (E : Fin n → Fin n → Bool) (r x : Fin n) (k : Nat)
    (fixed : ∀ y, mark E r (k+1) y = mark E r k y) :
    mark E r k x = true ↔ Reach (fun a b => E a b = true) r x := by
  constructor
  · exact markSound k
  · intro h
    refine closedReach (S := fun i => mark E r k i = true) h (markRoot E r k) ?_
    intro a b ha he
    rw [← fixed b]
    simp only [mark, Bool.or_eq_true, decide_eq_true_eq]
    exact .inr ⟨a,ha,he⟩

abbrev Pairs (n : Nat) := List (Fin n × Fin n)
def edge {n : Nat} (p : Pairs n) (x y : Fin n) : Bool :=
  p.any (fun (a,b) => (x == a && y == b) || (x == b && y == a))

def union {n : Nat} (m e : Pairs n) (x y : Fin n) : Bool := edge m x y || edge e x y
def row {n : Nat} (m e : Pairs n) (r : Fin n) : Bool := decide (∀ x, mark (union m e) r n x = true)

theorem rowCorrect {n : Nat} (m e : Pairs n) (r : Fin n)
    (fixed : ∀ x, mark (union m e) r (n+1) x = mark (union m e) r n x) :
    row m e r = true ↔ ∀ x, Reach (fun a b => union m e a b = true) r x := by
  simp only [row, decide_eq_true_eq]
  exact ⟨fun h x => (exactMark (union m e) r x n fixed).mp (h x),
    fun h x => (exactMark (union m e) r x n fixed).mpr (h x)⟩

def matchings {n : Nat} : Nat → List (Fin n) → List (Pairs n)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | k+1, a :: as => as.flatMap (fun b =>
      (matchings k (as.filter (· != b))).map (fun t => (a,b)::t))

abbrev exterior4 := matchings 4 (List.finRange 4)
abbrev exterior6 := matchings 6 (List.finRange 6)

def fourA : Pairs 4 := [(0,1),(2,3)]
def fourB : Pairs 4 := [(0,2),(1,3)]
def fourC : Pairs 4 := [(0,3),(1,2)]
def sixA : Pairs 6 := [(0,3),(1,4),(2,5)]
def sixB : Pairs 6 := [(0,1),(2,4),(3,5)]
def sixC : Pairs 6 := [(0,2),(1,5),(3,4)]

theorem exterior4_size : exterior4.length = 3 := by decide +kernel
theorem exterior6_size : exterior6.length = 15 := by decide +kernel

theorem four_check : exterior4.all (fun e => row fourA e 0 == (row fourB e 0 ^^ row fourC e 0)) = true := by
  decide +kernel

theorem six_check : exterior6.all (fun e => row sixA e 0 == (row sixB e 0 ^^ row sixC e 0)) = true := by
  decide +kernel

theorem stable4 : exterior4.all (fun e => [fourA,fourB,fourC].all (fun m =>
  decide (∀ x : Fin 4, mark (union m e) 0 5 x = mark (union m e) 0 4 x))) = true := by
  decide +kernel

theorem stable6 : exterior6.all (fun e => [sixA,sixB,sixC].all (fun m =>
  decide (∀ x : Fin 6, mark (union m e) 0 7 x = mark (union m e) 0 6 x))) = true := by
  decide +kernel

#print axioms isolatedPair_notConnected
#print axioms rowCorrect
#print axioms four_check
#print axioms six_check
#print axioms stable4
#print axioms stable6
end LocalMatching

namespace LocalMatching

theorem edge_cons {n : Nat} (a b x y : Fin n) (p : Pairs n) :
    edge ((a,b)::p) x y = true ↔
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ edge p x y = true := by
  simp [edge, or_assoc]

theorem generatedComplete {n : Nat} (f : Fin n → Fin n) (k : Nat) (xs : List (Fin n))
    (size : xs.length ≤ k) (nd : xs.Nodup)
    (closed : ∀ x ∈ xs, f x ∈ xs)
    (inv : ∀ x ∈ xs, f (f x) = x)
    (noFix : ∀ x ∈ xs, f x ≠ x) :
    ∃ p ∈ matchings k xs, ∀ x y, edge p x y = true ↔ x ∈ xs ∧ f x = y := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨[], by simp [matchings], by simp [edge]⟩
    | cons a as => simp at size
  | succ k ih =>
    cases xs with
    | nil => exact ⟨[], by simp [matchings], by simp [edge]⟩
    | cons a as =>
      let b := f a
      have ma : a ∈ a::as := by simp
      have nab : b ≠ a := noFix a ma
      have mab : b ∈ as := (List.mem_cons.mp (closed a ma)).resolve_left nab
      have hab : f b = a := inv a ma
      have nd' := List.nodup_cons.mp nd
      let rem := as.filter (· != b)
      have memrem (x : Fin n) : x ∈ rem ↔ x ∈ as ∧ x ≠ b := by simp [rem]
      have size' : rem.length ≤ k := Nat.le_trans
        (List.length_filter_le (· != b) as) (Nat.le_of_succ_le_succ size)
      have ndrem : rem.Nodup := by
        exact nd'.2.sublist List.filter_sublist
      have mxs {x : Fin n} (h : x ∈ rem) : x ∈ a::as := by
        exact List.mem_cons_of_mem _ ((memrem x).mp h).1
      have clrem (x : Fin n) (h : x ∈ rem) : f x ∈ rem := by
        have hx := (memrem x).mp h
        have nx : x ≠ a := fun h => nd'.1 (h ▸ hx.1)
        have nf₁ : f x ≠ a := by
          intro ha
          apply hx.2
          calc
            x = f (f x) := (inv x (mxs h)).symm
            _ = b := by rw [ha]
        have nf₂ : f x ≠ b := by
          intro hb
          apply nx
          calc
            x = f (f x) := (inv x (mxs h)).symm
            _ = a := by rw [hb, hab]
        exact (memrem _).mpr
          ⟨(List.mem_cons.mp (closed x (mxs h))).resolve_left nf₁, nf₂⟩
      obtain ⟨p, hpm, hp⟩ := ih rem size' ndrem clrem
        (fun x hx => inv x (mxs hx)) (fun x hx => noFix x (mxs hx))
      refine ⟨(a,b)::p, ?_, ?_⟩
      · simp only [matchings, List.mem_flatMap, List.mem_map]
        exact ⟨b,mab,p,hpm,rfl⟩
      · intro x y
        rw [edge_cons, hp]
        constructor
        · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨mx,eq⟩)
          · exact ⟨ma,rfl⟩
          · exact ⟨List.mem_cons_of_mem _ mab,hab⟩
          · exact ⟨mxs mx,eq⟩
        · rintro ⟨mx,rfl⟩
          rcases List.mem_cons.mp mx with rfl | mx
          · exact .inl ⟨rfl,rfl⟩
          · by_cases h : x = b
            · subst x
              exact .inr (.inl ⟨rfl, hab⟩)
            · exact .inr (.inr ⟨(memrem x).mpr ⟨mx,h⟩,rfl⟩)

#print axioms generatedComplete
end LocalMatching

namespace LocalMatching

theorem Reach.congr {A : Type} {E F : A → A → Prop} {x y : A}
    (same : ∀ a b, E a b ↔ F a b) : Reach E x y ↔ Reach F x y := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact .tail ih ((same _ _).mp e)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact .tail ih ((same _ _).mpr e)

def ConnectedWith {n : Nat} (m : Pairs n) (f : Fin n → Fin n) (r : Fin n) :=
  ∀ x, Reach (fun a b => edge m a b = true ∨ f a = b) r x

def Exclusive (P Q : Prop) : Prop := (P ∧ ¬ Q) ∨ (Q ∧ ¬ P)

theorem exclusiveBool (a b : Bool) :
    ((a ^^ b) = true) ↔ Exclusive (a = true) (b = true) := by
  cases a <;> cases b <;> simp [Exclusive]

theorem arbitraryExteriorRule {n : Nat} (A B C : Pairs n) (f : Fin n → Fin n) (r : Fin n)
    (inv : ∀ x, f (f x) = x) (noFix : ∀ x, f x ≠ x)
    (chk : (matchings n (List.finRange n)).all
      (fun e => row A e r == (row B e r ^^ row C e r)) = true)
    (stable : (matchings n (List.finRange n)).all (fun e => [A,B,C].all
      (fun m => decide (∀ x, mark (union m e) r (n+1) x = mark (union m e) r n x))) = true) :
    ConnectedWith A f r ↔ Exclusive (ConnectedWith B f r) (ConnectedWith C f r) := by
  obtain ⟨e, he, adj⟩ := generatedComplete f n (List.finRange n)
    (by simp) (List.nodup_finRange n) (fun x _ => List.mem_finRange (f x))
    (fun x _ => inv x) (fun x _ => noFix x)
  have hEq : row A e r = (row B e r ^^ row C e r) := by
    simpa using List.all_eq_true.mp chk e he
  have hSt := List.all_eq_true.mp stable e he
  have agree (m : Pairs n) (hm : m ∈ [A,B,C]) :
      row m e r = true ↔ ConnectedWith m f r := by
    have fixed : ∀ x, mark (union m e) r (n+1) x = mark (union m e) r n x := by
      simpa only [decide_eq_true_eq] using List.all_eq_true.mp hSt m hm
    rw [rowCorrect m e r fixed]
    unfold ConnectedWith
    apply forall_congr'
    intro x
    apply Reach.congr
    intro a b
    rw [union, Bool.or_eq_true, adj]
    simp only [List.mem_finRange, true_and]
  rw [← agree A (by simp), ← agree B (by simp), ← agree C (by simp), hEq]
  exact exclusiveBool _ _

theorem four_identity (f : Fin 4 → Fin 4)
    (inv : ∀ x, f (f x) = x) (noFix : ∀ x, f x ≠ x) :
    ConnectedWith fourA f 0 ↔ Exclusive (ConnectedWith fourB f 0) (ConnectedWith fourC f 0) :=
  arbitraryExteriorRule fourA fourB fourC f 0 inv noFix four_check stable4

theorem six_identity (f : Fin 6 → Fin 6)
    (inv : ∀ x, f (f x) = x) (noFix : ∀ x, f x ≠ x) :
    ConnectedWith sixA f 0 ↔ Exclusive (ConnectedWith sixB f 0) (ConnectedWith sixC f 0) :=
  arbitraryExteriorRule sixA sixB sixC f 0 inv noFix six_check stable6

#print axioms four_identity
#print axioms six_identity
end LocalMatching

namespace LocalMatching

def PairUnion {A : Type} (m e : Port A → Port A) (x y : Port A) := m x = y ∨ e x = y

theorem swapMate {X : Type} (f : X → X) (inv : ∀ x, f (f x) = x)
    {x y : X} (h : f x = y) : f y = x := by rw [← h, inv]

theorem matchedOldIff {A : Type} {m e : Port A → Port A} {s t : A}
    (mi : ∀ x, m (m x) = x) (ei : ∀ x, e (e x) = x)
    (ml : m .left = .right) (el : e .left = .keep s) (er : e .right = .keep t)
    (x y : Port A) :
    Old (fun a b => PairUnion m e (.keep a) (.keep b)) s t x y ↔ PairUnion m e x y := by
  have mr := swapMate m mi ml
  have es := swapMate e ei el
  have et := swapMate e ei er
  constructor
  · intro h
    cases h with
    | retained h => exact h
    | enterL => exact .inr es
    | exitL => exact .inr el
    | enterR => exact .inr et
    | exitR => exact .inr er
    | acrossLR => exact .inl ml
    | acrossRL => exact .inl mr
  · intro h
    cases x with
    | keep a =>
      cases y with
      | keep b => exact .retained h
      | left =>
        rcases h with hm | he
        · have hh := swapMate m mi hm
          rw [ml] at hh
          contradiction
        · have hh := swapMate e ei he
          rw [el] at hh
          cases hh
          exact .enterL
      | right =>
        rcases h with hm | he
        · have hh := swapMate m mi hm
          rw [mr] at hh
          contradiction
        · have hh := swapMate e ei he
          rw [er] at hh
          cases hh
          exact .enterR
    | left =>
      rcases h with hm | he
      · rw [ml] at hm
        cases hm
        exact .acrossLR
      · rw [el] at he
        cases he
        exact .exitL
    | right =>
      rcases h with hm | he
      · rw [mr] at hm
        cases hm
        exact .acrossRL
      · rw [er] at he
        cases he
        exact .exitR

theorem matchedCommonPairContracts {A : Type} {m e : Port A → Port A} {s t r : A}
    (mi : ∀ x, m (m x) = x) (ei : ∀ x, e (e x) = x)
    (ml : m .left = .right) (el : e .left = .keep s) (er : e .right = .keep t) :
    (∀ x, Reach (PairUnion m e) (.keep r) x) ↔
      ∀ x, Reach (New (fun a b => PairUnion m e (.keep a) (.keep b)) s t) r x := by
  have re := matchedOldIff mi ei ml el er
  constructor
  · intro h
    apply contractCommonPair.mp
    exact fun x => (Reach.congr re).mpr (h x)
  · intro h x
    exact (Reach.congr re).mp ((contractCommonPair.mpr h) x)

theorem matchedCommonPairIsolated {A : Type} {m e : Port A → Port A} {r : A}
    (mi : ∀ x, m (m x) = x) (ei : ∀ x, e (e x) = x)
    (ml : m .left = .right) (el : e .left = .right) :
    ¬ (∀ x, Reach (PairUnion m e) (.keep r) x) := by
  have mr := swapMate m mi ml
  have er := swapMate e ei el
  apply isolatedPair_notConnected
  intro a b
  constructor
  · rintro (h|h)
    · have hh := swapMate m mi h
      rw [ml] at hh
      contradiction
    · have hh := swapMate e ei h
      rw [el] at hh
      contradiction
  · rintro (h|h)
    · have hh := swapMate m mi h
      rw [mr] at hh
      contradiction
    · have hh := swapMate e ei h
      rw [er] at hh
      contradiction

#print axioms matchedCommonPairContracts
#print axioms matchedCommonPairIsolated
end LocalMatching

namespace LocalMatching

def retainedMate {A : Type} (m : Port A → Port A) (x : A) : A :=
  match m (.keep x) with
  | .keep y => y
  | _ => x

def shortenedExterior {A : Type} (e : Port A → Port A) (s t x : A) : A :=
  match e (.keep x) with
  | .keep y => y
  | .left => t
  | .right => s

theorem retainedMate_spec {A : Type} {m : Port A → Port A}
    (mi : ∀ x, m (m x) = x) (ml : m .left = .right) (x : A) :
    m (.keep x) = .keep (retainedMate m x) := by
  unfold retainedMate
  cases h : m (.keep x) with
  | keep y => rfl
  | left =>
    have h' := swapMate m mi h
    rw [ml] at h'
    contradiction
  | right =>
    have h' := swapMate m mi h
    rw [swapMate m mi ml] at h'
    contradiction

theorem shortenedExterior_spec {A : Type} {e : Port A → Port A} {s t : A}
    (ei : ∀ x, e (e x) = x) (el : e .left = .keep s) (er : e .right = .keep t)
    (x y : A) :
    shortenedExterior e s t x = y ↔
      e (.keep x) = .keep y ∨ (x=s ∧ y=t) ∨ (x=t ∧ y=s) := by
  have es := swapMate e ei el
  have et := swapMate e ei er
  have diff : s ≠ t := by
    intro q
    rw [q, et] at es
    contradiction
  unfold shortenedExterior
  cases h : e (.keep x) with
  | keep z =>
    have hs : x ≠ s := by intro q; subst x; rw [es] at h; contradiction
    have ht : x ≠ t := by intro q; subst x; rw [et] at h; contradiction
    simp [hs,ht]
  | left =>
    have eq := swapMate e ei h
    rw [el] at eq
    cases eq
    simp [diff, eq_comm]
  | right =>
    have eq := swapMate e ei h
    rw [er] at eq
    cases eq
    simp [Ne.symm diff, eq_comm]

theorem shortenedExteriorInvolutive {A : Type} {e : Port A → Port A} {s t : A}
    (ei : ∀ x, e (e x) = x) (el : e .left = .keep s) (er : e .right = .keep t) :
    ∀ x, shortenedExterior e s t (shortenedExterior e s t x) = x := by
  intro x
  let y := shortenedExterior e s t x
  have h := (shortenedExterior_spec ei el er x y).mp rfl
  apply (shortenedExterior_spec ei el er y x).mpr
  rcases h with h | ⟨hs,ht⟩ | ⟨ht,hs⟩
  · exact .inl (swapMate e ei h)
  · exact .inr (.inr ⟨ht,hs⟩)
  · exact .inr (.inl ⟨hs,ht⟩)

theorem shortenedExteriorNoFix {A : Type} {e : Port A → Port A} {s t : A}
    (ei : ∀ x, e (e x) = x) (en : ∀ x, e x ≠ x)
    (el : e .left = .keep s) (er : e .right = .keep t) :
    ∀ x, shortenedExterior e s t x ≠ x := by
  have diff : s ≠ t := by
    intro q
    have a := swapMate e ei el
    have b := swapMate e ei er
    rw [q, b] at a
    contradiction
  intro x h
  rcases (shortenedExterior_spec ei el er x x).mp h with h | ⟨a,b⟩ | ⟨a,b⟩
  · exact en _ h
  · exact diff (a.symm.trans b)
  · exact diff (b.symm.trans a)

theorem retainedMateInvolutive {A : Type} {m : Port A → Port A}
    (mi : ∀ x, m (m x) = x) (ml : m .left = .right) :
    ∀ x, retainedMate m (retainedMate m x) = x := by
  intro x
  have h := mi (.keep x)
  rw [retainedMate_spec mi ml x, retainedMate_spec mi ml (retainedMate m x)] at h
  exact Port.keep.inj h

theorem retainedMateNoFix {A : Type} {m : Port A → Port A}
    (mi : ∀ x, m (m x) = x) (mn : ∀ x, m x ≠ x) (ml : m .left = .right) :
    ∀ x, retainedMate m x ≠ x := by
  intro x h
  exact mn (.keep x) ((retainedMate_spec mi ml x).trans (congrArg Port.keep h))

theorem matchedContractionExact {A : Type} {m e : Port A → Port A} {s t r : A}
    (mi : ∀ x, m (m x) = x) (ei : ∀ x, e (e x) = x)
    (ml : m .left = .right) (el : e .left = .keep s) (er : e .right = .keep t) :
    (∀ x, Reach (PairUnion m e) (.keep r) x) ↔
      ∀ x, Reach (fun a b => retainedMate m a = b ∨ shortenedExterior e s t a = b) r x := by
  rw [matchedCommonPairContracts mi ei ml el er]
  apply forall_congr'
  intro x
  apply Reach.congr
  intro u v
  change (m (.keep u) = .keep v ∨ e (.keep u) = .keep v) ∨ _ ↔ _
  rw [retainedMate_spec mi ml u, shortenedExterior_spec ei el er]
  simp only [Port.keep.injEq, or_assoc]

#print axioms retainedMateInvolutive
#print axioms retainedMateNoFix
#print axioms shortenedExteriorInvolutive
#print axioms shortenedExteriorNoFix
#print axioms matchedContractionExact
end LocalMatching

namespace LocalMatching

def MatchConnected {A : Type} (m e : A → A) (r : A) : Prop :=
  ∀ x, Reach (fun a b => m a = b ∨ e a = b) r x

theorem liftCommonPairIdentity {A : Type} {m₁ m₂ m₃ : Port A → Port A}
    (e : Port A → Port A) (r : A)
    (i₁ : ∀ x, m₁ (m₁ x) = x) (i₂ : ∀ x, m₂ (m₂ x) = x) (i₃ : ∀ x, m₃ (m₃ x) = x)
    (c₁ : m₁ .left = .right) (c₂ : m₂ .left = .right) (c₃ : m₃ .left = .right)
    (ei : ∀ x, e (e x) = x) (en : ∀ x, e x ≠ x)
    (small : ∀ f : A → A, (∀ x, f (f x) = x) → (∀ x, f x ≠ x) →
      (MatchConnected (retainedMate m₁) f r ↔
        Exclusive (MatchConnected (retainedMate m₂) f r) (MatchConnected (retainedMate m₃) f r))) :
    MatchConnected m₁ e (.keep r) ↔
      Exclusive (MatchConnected m₂ e (.keep r)) (MatchConnected m₃ e (.keep r)) := by
  cases el : e .left with
  | left => exact (en _ el).elim
  | right =>
    have n₁ := matchedCommonPairIsolated (r := r) i₁ ei c₁ el
    have n₂ := matchedCommonPairIsolated (r := r) i₂ ei c₂ el
    have n₃ := matchedCommonPairIsolated (r := r) i₃ ei c₃ el
    exact ⟨fun h => (n₁ h).elim, fun h =>
      h.elim (fun a => (n₂ a.1).elim) (fun a => (n₃ a.1).elim)⟩
  | keep s =>
    cases er : e .right with
    | left =>
      have bad := swapMate e ei er
      rw [el] at bad
      contradiction
    | right => exact (en _ er).elim
    | keep t =>
      have h₁ := matchedContractionExact (r := r) i₁ ei c₁ el er
      have h₂ := matchedContractionExact (r := r) i₂ ei c₂ el er
      have h₃ := matchedContractionExact (r := r) i₃ ei c₃ el er
      change (∀ x, Reach (PairUnion m₁ e) (.keep r) x) ↔
        Exclusive (∀ x, Reach (PairUnion m₂ e) (.keep r) x) (∀ x, Reach (PairUnion m₃ e) (.keep r) x)
      rw [h₁, h₂, h₃]
      exact small (shortenedExterior e s t) (shortenedExteriorInvolutive ei el er)
        (shortenedExteriorNoFix ei en el er)

theorem Reach.map {A B : Type} {E : A → A → Prop} {F : B → B → Prop}
    (κ : A → B) (preserves : ∀ a b, E a b → F (κ a) (κ b))
    {a b : A} (path : Reach E a b) :
    Reach F (κ a) (κ b) := by
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (preserves _ _ e)

theorem connectedRelabel {A B : Type} {E : A → A → Prop} {F : B → B → Prop}
    (κ : A → B) (τ : B → A) (leftInv : ∀ a, τ (κ a) = a)
    (rightInv : ∀ b, κ (τ b) = b) (preserves : ∀ a b, E a b ↔ F (κ a) (κ b)) (r : A) :
    (∀ a, Reach E r a) ↔ (∀ b, Reach F (κ r) b) := by
  constructor
  · intro h b
    have hr := Reach.map κ (fun a b h => (preserves a b).mp h) (h (τ b))
    simpa only [rightInv] using hr
  · intro h a
    have back (u v : B) (e : F u v) : E (τ u) (τ v) := by
      apply (preserves _ _).mpr
      simpa only [rightInv] using e
    have hr := Reach.map τ back (h (κ a))
    simpa only [leftInv] using hr

#print axioms liftCommonPairIdentity
#print axioms connectedRelabel
end LocalMatching
namespace LocalMatching

deriving instance DecidableEq for Port

def extendMate {A : Type} (m : A → A) : Port A → Port A
  | .keep x => .keep (m x)
  | .left => .right
  | .right => .left

def twist {A : Type} [DecidableEq A] (a : A) : Port A → Port A
  | .keep x => if x = a then .left else .keep x
  | .left => .keep a
  | .right => .right

theorem twist_involutive {A : Type} [DecidableEq A] (a : A) (x : Port A) :
    twist a (twist a x) = x := by
  cases x with
  | left => simp [twist]
  | right => simp [twist]
  | keep y =>
    by_cases h : y = a
    · subst y; simp [twist]
    · simp [twist,h]

theorem twist_injective {A : Type} [DecidableEq A] (a : A) {x y : Port A}
    (h : twist a x = twist a y) : x = y :=
  (twist_involutive a x).symm.trans ((congrArg (twist a) h).trans (twist_involutive a y))

def crossedMate {A : Type} [DecidableEq A] (a : A) (m : A → A) (x : Port A) : Port A :=
  twist a (extendMate m (twist a x))

theorem extendMate_involutive {A : Type} (m : A → A) (hm : ∀ x, m (m x) = x) :
    ∀ x, extendMate m (extendMate m x) = x := by
  intro x
  cases x <;> simp [extendMate,hm]

theorem extendMate_nofix {A : Type} (m : A → A) (hm : ∀ x, m x ≠ x) :
    ∀ x, extendMate m x ≠ x := by
  intro x
  cases x <;> simp [extendMate,hm]

theorem crossedMate_involutive {A : Type} [DecidableEq A] (a : A) (m : A → A)
    (hm : ∀ x, m (m x) = x) : ∀ x, crossedMate a m (crossedMate a m x) = x := by
  intro x
  simp only [crossedMate, twist_involutive, extendMate_involutive m hm]

theorem crossedMate_nofix {A : Type} [DecidableEq A] (a : A) (m : A → A)
    (hm : ∀ x, m x ≠ x) : ∀ x, crossedMate a m x ≠ x := by
  intro x h
  have he := congrArg (twist a) h
  simp only [crossedMate, twist_involutive] at he
  exact extendMate_nofix m hm _ he

theorem crossed_left {A : Type} [DecidableEq A] (a : A) (m : A → A) (h : m a ≠ a) :
    crossedMate a m .left = .keep (m a) := by simp [crossedMate,twist,extendMate,h]

theorem crossed_right {A : Type} [DecidableEq A] (a : A) (m : A → A) :
    crossedMate a m .right = .keep a := by simp [crossedMate,twist,extendMate]

theorem removeExtend {A : Type} (m : A → A) (a : A) :
    retainedMate (extendMate m) a = m a := rfl

theorem removeCrossed {A : Type} [DecidableEq A] (a : A) (m : A → A)
    (mi : ∀ x, m (m x) = x) (mn : ∀ x, m x ≠ x) (x : A) :
    shortenedExterior (crossedMate a m) (m a) a x = m x := by
  by_cases ha : x = a
  · subst x
    simp [shortenedExterior,crossedMate,twist,extendMate]
  · by_cases hma : m x = a
    · have hx : x = m a := (mi x).symm.trans (congrArg m hma)
      subst x
      simp [shortenedExterior,crossedMate,twist,extendMate,mn,mi]
    · simp [shortenedExterior,crossedMate,twist,extendMate,ha,hma]

theorem extendCross_connected {A : Type} [DecidableEq A] (a r : A) (m e : A → A)
    (mi : ∀ x, m (m x) = x) (ei : ∀ x, e (e x) = x) (en : ∀ x, e x ≠ x) :
    MatchConnected (extendMate m) (crossedMate a e) (.keep r) ↔ MatchConnected m e r := by
  change (∀ x, Reach (PairUnion (extendMate m) (crossedMate a e)) (.keep r) x) ↔ _
  rw [matchedContractionExact (extendMate_involutive m mi) (crossedMate_involutive a e ei) rfl
    (crossed_left a e (en a)) (crossed_right a e)]
  simp only [removeExtend, removeCrossed a e ei en, MatchConnected]

theorem matchConnected_comm {A : Type} (m e : A → A) (r : A) :
    MatchConnected m e r ↔ MatchConnected e m r := by
  unfold MatchConnected
  apply forall_congr'
  intro x
  apply Reach.congr
  intro u v
  exact Or.comm

theorem crossCross_notConnected {A : Type} [DecidableEq A] (a r : A) (m e : A → A)
    (hr : r ≠ a) (mi : ∀ x, m (m x) = x) (ei : ∀ x, e (e x) = x) :
    ¬ MatchConnected (crossedMate a m) (crossedMate a e) (.keep r) := by
  intro h
  have equiv : ∀ x y, (crossedMate a m x = y ∨ crossedMate a e x = y) ↔
      PairUnion (extendMate m) (extendMate e) (twist a x) (twist a y) := by
    intro x y
    unfold PairUnion
    have he (f : A → A) :
      crossedMate a f x = y ↔ extendMate f (twist a x) = twist a y := by
      constructor
      · intro hi
        have hi' := congrArg (twist a) hi
        simpa only [crossedMate,twist_involutive] using hi'
      · intro hi
        simp only [crossedMate,hi,twist_involutive]
    rw [he,he]
  have h' := (connectedRelabel (twist a) (twist a) (twist_involutive a)
    (twist_involutive a) equiv (.keep r)).mp h
  have h'' : ∀ x, Reach (PairUnion (extendMate m) (extendMate e)) (.keep r) x := by
     simpa [twist,hr] using h'
  exact matchedCommonPairIsolated (extendMate_involutive m mi)
    (extendMate_involutive e ei) rfl rfl h''

#print axioms extendCross_connected
#print axioms crossCross_notConnected
end LocalMatching

namespace LocalMatching

@[reducible] def Space : Nat → Type
  | 0 => Fin 2
  | k+1 => Port (Space k)

def spaceDec : (k : Nat) → DecidableEq (Space k)
  | 0 => inferInstanceAs (DecidableEq (Fin 2))
  | k+1 => letI := spaceDec k
    inferInstanceAs (DecidableEq (Port (Space k)))

instance (k : Nat) : DecidableEq (Space k) := spaceDec k

def first : (k : Nat) → Space k
  | 0 => (0 : Fin 2)
  | k+1 => Port.keep (first k)

def last : (k : Nat) → Space k
  | 0 => (1 : Fin 2)
  | _+1 => Port.right

theorem first_ne_last (k : Nat) : first k ≠ last k := by
  cases k with
  | zero => decide
  | succ k =>
    intro h
    cases h

def Bits : Nat → Type
  | 0 => Unit
  | k+1 => Bool × Bits k

def complement : (k : Nat) → Bits k → Bits k
  | 0, _ => ()
  | k+1, bits => (!bits.1, complement k bits.2)

def basis : (k : Nat) → Bits k → Space k → Space k
  | 0, _ => fun x : Fin 2 => if x = 0 then (1 : Fin 2) else (0 : Fin 2)
  | k+1, bits => if bits.1 then extendMate (basis k bits.2) else crossedMate (last k) (basis k bits.2)

theorem basis_is_matching (k : Nat) (bits : Bits k) :
    (∀ x, basis k bits (basis k bits x) = x) ∧ (∀ x, basis k bits x ≠ x) := by
  induction k with
  | zero =>
    have h : (∀ x : Fin 2, (if (if x=0 then (1:Fin 2) else 0)=0 then 1 else 0) = x) ∧
        (∀ x : Fin 2, (if x=0 then (1:Fin 2) else 0) ≠ x) := by decide +kernel
    exact h
  | succ k ih =>
    change Bool × Bits k at bits
    rcases bits with ⟨flag,sub⟩
    rcases ih sub with ⟨invol,nofix⟩
    cases flag
    · exact ⟨crossedMate_involutive _ _ invol, crossedMate_nofix _ _ nofix⟩
    · exact ⟨extendMate_involutive _ invol, extendMate_nofix _ nofix⟩

theorem crossExtend_connected {A : Type} [DecidableEq A] (a r : A) (m e : A → A)
    (mi : ∀ x, m (m x) = x) (mn : ∀ x, m x ≠ x) (ei : ∀ x, e (e x) = x) :
    MatchConnected (crossedMate a m) (extendMate e) (.keep r) ↔ MatchConnected m e r :=
  (matchConnected_comm _ _ _).trans ((extendCross_connected a r e m ei mi mn).trans
    (matchConnected_comm _ _ _))

theorem basisComplement (k : Nat) (bits test : Bits k) :
    MatchConnected (basis k bits) (basis k test) (first k) ↔ test = complement k bits := by
  induction k with
  | zero =>
    constructor
    · intro _; cases test; rfl
    · intro _
      change ∀ x : Fin 2, Reach _ (0 : Fin 2) x
      intro x
      rcases (show ∀ a : Fin 2, a=0 ∨ a=1 from by decide +kernel) x with hx|hx
      · subst x; exact .refl
      · subst x; exact .tail .refl (.inl rfl)
  | succ k ih =>
    change Bool × Bits k at bits test
    rcases bits with ⟨i,p⟩
    rcases test with ⟨j,q⟩
    rcases basis_is_matching k p with ⟨pi,pn⟩
    rcases basis_is_matching k q with ⟨qi,qn⟩
    cases i <;> cases j
    · have bad := crossCross_notConnected (last k) (first k) _ _
        (first_ne_last k) pi qi
      exact ⟨fun h => (bad h).elim, fun h => by cases h⟩
    · have h := crossExtend_connected (last k) (first k) _ _ pi pn qi
      change MatchConnected (crossedMate (last k) (basis k p)) (extendMate (basis k q))
          (.keep (first k)) ↔ (true,q) = (true,complement k p)
      rw [h, ih]
      simp
    · have h := extendCross_connected (last k) (first k) _ _ pi qi qn
      change MatchConnected (extendMate (basis k p)) (crossedMate (last k) (basis k q))
          (.keep (first k)) ↔ (false,q) = (false,complement k p)
      rw [h, ih]
      simp
    · have bad := matchedCommonPairIsolated (r:=first k)
        (extendMate_involutive _ pi) (extendMate_involutive _ qi) rfl rfl
      exact ⟨fun h => (bad h).elim, fun h => by cases h⟩

#print axioms basis_is_matching
#print axioms basisComplement
end LocalMatching

namespace LocalMatching

def conjugate {A : Type} (τ m : A → A) (x : A) := τ (m (τ x))

theorem conjugate_involutive {A : Type} {τ m : A → A} (t : ∀ x, τ (τ x) = x)
    (p : ∀ x, m (m x) = x) : ∀ x, conjugate τ m (conjugate τ m x) = x := by
  intro x
  simp only [conjugate,t,p]

theorem conjugate_nofix {A : Type} {τ m : A → A} (t : ∀ x, τ (τ x) = x)
    (p : ∀ x, m x ≠ x) : ∀ x, conjugate τ m x ≠ x := by
  intro x h
  have he := congrArg τ h
  simp only [conjugate,t] at he
  exact p _ he

theorem conjugateConnected {A : Type} {τ m e : A → A} (t : ∀ x, τ (τ x) = x) (r : A) :
    MatchConnected m e r ↔ MatchConnected (conjugate τ m) (conjugate τ e) (τ r) := by
  apply connectedRelabel τ τ t t
  intro x y
  simp only [conjugate, t]
  have q (f : A → A) : f x = y ↔ τ (f x) = τ y := by
    constructor
    · exact congrArg τ
    · intro h
      have hh := congrArg τ h
      simpa only [t] using hh
  rw [← q m, ← q e]

theorem conjugateTwice {A : Type} {τ m : A → A} (t : ∀ x, τ (τ x) = x) :
    conjugate τ (conjugate τ m) = m := by
  funext x
  simp only [conjugate,t]

theorem crossed_conjugate {A : Type} [DecidableEq A] (a : A) (e : A → A) :
    crossedMate a e = conjugate (twist a) (extendMate e) := rfl

theorem normalizedCrossedExterior {A : Type} [DecidableEq A] (a r : A)
    (m : Port A → Port A) (e : A → A) (hr : r ≠ a) :
    MatchConnected m (crossedMate a e) (.keep r) ↔
      MatchConnected (conjugate (twist a) m) (extendMate e) (.keep r) := by
  have h := conjugateConnected (m := m) (e := crossedMate a e) (twist_involutive a) (.keep r)
  rw [crossed_conjugate, conjugateTwice (twist_involutive a)] at h
  simpa only [crossed_conjugate, twist, hr, ite_false] using h

def lowerRow {A : Type} (m : Port A → Port A) : Option (A → A) :=
  match m .left, m .right with
  | .keep s, .keep t => some (shortenedExterior m s t)
  | _, _ => none

theorem lowerRow_none {A : Type} {m : Port A → Port A}
    (mi : ∀ x, m (m x) = x) (mn : ∀ x, m x ≠ x)
    (h : lowerRow m = none) : m .left = .right := by
  unfold lowerRow at h
  cases hl : m .left with
  | left => exact (mn _ hl).elim
  | right => rfl
  | keep s =>
    cases hr : m .right with
    | left =>
      have q := swapMate m mi hr
      rw [hl] at q
      contradiction
    | right => exact (mn _ hr).elim
    | keep t =>
      simp [hl,hr] at h

theorem lowerRow_some {A : Type} {m : Port A → Port A} {red : A → A}
    (h : lowerRow m = some red) :
    ∃ s t, m .left = .keep s ∧ m .right = .keep t ∧ red = shortenedExterior m s t := by
  unfold lowerRow at h
  cases hl : m .left <;> cases hr : m .right <;> simp [hl,hr] at h
  exact ⟨_,_,rfl,rfl,h.symm⟩

theorem lowerRow_spec {A : Type} {m : Port A → Port A} (e : A → A) (r : A)
    (mi : ∀ x, m (m x) = x) (mn : ∀ x, m x ≠ x) (ei : ∀ x, e (e x) = x) :
    MatchConnected m (extendMate e) (.keep r) ↔
      (match lowerRow m with | none => False | some red => MatchConnected red e r) := by
  cases hp : lowerRow m with
  | none =>
    have h := lowerRow_none mi mn hp
    exact ⟨fun conn => matchedCommonPairIsolated mi (extendMate_involutive e ei) h rfl conn, False.elim⟩
  | some red =>
    obtain ⟨s,t,hl,hr,rfl⟩ := lowerRow_some hp
    have q := matchedContractionExact (r:=r) (extendMate_involutive e ei) mi rfl hl hr
    have h : MatchConnected (extendMate e) m (.keep r) ↔
        MatchConnected e (shortenedExterior m s t) r := by
      change MatchConnected (extendMate e) m (.keep r) ↔
        MatchConnected (retainedMate (extendMate e)) (shortenedExterior m s t) r at q
      have eq : retainedMate (extendMate e) = e := funext (removeExtend e)
      rw [eq] at q
      exact q
    exact (matchConnected_comm _ _ _).trans (h.trans (matchConnected_comm _ _ _))

theorem lowerRow_valid {A : Type} {m : Port A → Port A} {red : A → A}
    (mi : ∀ x, m (m x) = x) (mn : ∀ x, m x ≠ x)
    (hp : lowerRow m = some red) :
    (∀ x, red (red x) = x) ∧ (∀ x, red x ≠ x) := by
  obtain ⟨s,t,hl,hr,rfl⟩ := lowerRow_some hp
  exact ⟨shortenedExteriorInvolutive mi hl hr, shortenedExteriorNoFix mi mn hl hr⟩

def projected : (k : Nat) → (Space k → Space k) → Bits k → Bool
  | 0, _, _ => true
  | k+1, m, bits =>
    let normal := if bits.1 then m else conjugate (twist (last k)) m
    match lowerRow normal with
    | none => false
    | some red => projected k red bits.2

theorem projectedCorrect (k : Nat) (m : Space k → Space k) (bits : Bits k)
    (mi : ∀ x, m (m x) = x) (mn : ∀ x, m x ≠ x) :
    projected k m bits = true ↔ MatchConnected m (basis k bits) (first k) := by
  induction k with
  | zero =>
    constructor
    · intro _
      change ∀ x : Fin 2, Reach _ (0 : Fin 2) x
      intro x
      rcases (show ∀ a : Fin 2, a=0 ∨ a=1 from by decide +kernel) x with hx|hx
      · subst x; exact .refl
      · subst x; exact .tail .refl (.inr rfl)
    · intro _; rfl
  | succ k ih =>
    change Bool × Bits k at bits
    rcases bits with ⟨head,rest⟩
    let q : Space k → Space k := basis k rest
    let norm : Port (Space k) → Port (Space k) :=
      if head then m else conjugate (twist (last k)) m
    have normi : ∀ x, norm (norm x) = x := by
      cases head
      · exact conjugate_involutive (twist_involutive (last k)) mi
      · exact mi
    have normn : ∀ x, norm x ≠ x := by
      cases head
      · exact conjugate_nofix (twist_involutive (last k)) mn
      · exact mn
    have eqConn :
        MatchConnected m (basis (k+1) (head,rest)) (first (k+1)) ↔
          MatchConnected norm (extendMate q) (.keep (first k)) := by
      cases head
      · exact normalizedCrossedExterior (last k) (first k) m q (first_ne_last k)
      · exact Iff.rfl
    rw [eqConn, lowerRow_spec q (first k) normi normn (basis_is_matching k rest).1]
    change (match lowerRow norm with | none => false | some red => projected k red rest) = true ↔ _
    cases hp : lowerRow norm with
    | none => simp
    | some red =>
      rcases lowerRow_valid normi normn hp with ⟨ri,rn⟩
      exact ih red rest ri rn

#print axioms lowerRow_spec
#print axioms projectedCorrect
end LocalMatching

namespace LocalMatching

def bitsDec : (k : Nat) → DecidableEq (Bits k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k+1 => letI := bitsDec k
    inferInstanceAs (DecidableEq (Bool × Bits k))

instance (k : Nat) : DecidableEq (Bits k) := bitsDec k

def sumBits : (k : Nat) → (Bits k → Bool) → Bool
  | 0, h => h ()
  | k+1, h => sumBits k (fun p => h (false,p)) ^^ sumBits k (fun p => h (true,p))

theorem sumBits_congr (k : Nat) {f g : Bits k → Bool} (hg : ∀ x, f x = g x) :
    sumBits k f = sumBits k g := by
  exact congrArg (sumBits k) (funext hg)

theorem sumBits_zero (k : Nat) :
    sumBits k (fun _ => false) = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumBits,ih]

theorem sumBits_select (k : Nat) (f : Bits k → Bool) (i : Bits k) :
    sumBits k (fun j => if j = i then f j else false) = f i := by
  induction k with
  | zero => cases i; rfl
  | succ k ih =>
    change Bool × Bits k at i
    rcases i with ⟨head,rest⟩
    cases head
    · change (sumBits k (fun j => if (false,j) = (false,rest) then f (false,j) else false) ^^
        sumBits k (fun j => if (true,j) = (false,rest) then f (true,j) else false)) = f (false,rest)
      have a : sumBits k (fun j => if (false,j) = (false,rest) then f (false,j) else false) =
          f (false,rest) := by
        simp only [Prod.mk.injEq, true_and]
        exact ih (fun j => f (false,j)) rest
      have b : sumBits k (fun j => if (true,j) = (false,rest) then f (true,j) else false) = false := by
        simp [sumBits_zero]
      rw [a,b]
      simp
    · change (sumBits k (fun j => if (false,j) = (true,rest) then f (false,j) else false) ^^
        sumBits k (fun j => if (true,j) = (true,rest) then f (true,j) else false)) = f (true,rest)
      have a : sumBits k (fun j => if (false,j) = (true,rest) then f (false,j) else false) = false := by
        simp [sumBits_zero]
      have b : sumBits k (fun j => if (true,j) = (true,rest) then f (true,j) else false) =
          f (true,rest) := by
        simp only [Prod.mk.injEq, true_and]
        exact ih (fun j => f (true,j)) rest
      rw [a,b]
      simp

theorem complement_involutive (k : Nat) (b : Bits k) : complement k (complement k b) = b := by
  induction k with
  | zero => cases b; rfl
  | succ k ih =>
    change Bool × Bits k at b
    rcases b with ⟨p,q⟩
    change (!!p, complement k (complement k q)) = (p,q)
    simp [ih q]

def expand (k : Nat) (coeff : Bits k → Bool) (e : Space k → Space k) : Bool :=
  sumBits k (fun u => coeff u && projected k e u)

theorem expand_on_basis (k : Nat) (coeff : Bits k → Bool) (t : Bits k) :
    expand k coeff (basis k (complement k t)) = coeff t := by
  unfold expand
  rw [← sumBits_select k coeff t]
  apply sumBits_congr
  intro u
  have fact : projected k (basis k (complement k t)) u = true ↔ u = t := by
    rw [projectedCorrect _ _ _ (basis_is_matching _ _).1 (basis_is_matching _ _).2,
      basisComplement, complement_involutive]
  by_cases q : u = t
  · have ht := fact.mpr q
    rw [ht]
    simp [q]
  · have f : projected k (basis k (complement k t)) u = false := by
      cases h : projected k (basis k (complement k t)) u with
      | false => rfl
      | true => exact (q (fact.mp h)).elim
    simp [q,f]

def HasExpansion (k : Nat) (m : Space k → Space k) (coeff : Bits k → Bool) : Prop :=
  ∀ (e : Space k → Space k), (∀ x, e (e x) = x) → (∀ x, e x ≠ x) →
    (MatchConnected m e (first k) ↔ expand k coeff e = true)

theorem coefficient_from_expansion (k : Nat) (m : Space k → Space k) (coeff : Bits k → Bool)
    (mi : ∀ x, m (m x) = x) (mn : ∀ x, m x ≠ x) (span : HasExpansion k m coeff) :
    ∀ t, coeff t = projected k m (complement k t) := by
  intro t
  let e := basis k (complement k t)
  have h := span e (basis_is_matching _ _).1 (basis_is_matching _ _).2
  rw [expand_on_basis] at h
  have r := projectedCorrect k m (complement k t) mi mn
  have v := h.symm.trans r.symm
  cases a : coeff t <;> cases b : projected k m (complement k t) <;> simp_all

theorem factorization_of_span (k : Nat) (m e : Space k → Space k)
    (mi : ∀ x, m (m x) = x) (mn : ∀ x, m x ≠ x)
    (ei : ∀ x, e (e x) = x) (en : ∀ x, e x ≠ x)
    (span : ∃ coeff, HasExpansion k m coeff) :
    MatchConnected m e (first k) ↔
      sumBits k (fun t => projected k m (complement k t) && projected k e t) = true := by
  obtain ⟨coeff,h⟩ := span
  have hv := coefficient_from_expansion k m coeff mi mn h
  have eq : coeff = fun t => projected k m (complement k t) := funext hv
  subst coeff
  exact h e ei en

#print axioms coefficient_from_expansion
#print axioms factorization_of_span
end LocalMatching

namespace LocalMatching

def place (k : Nat) (b : Bool) (c : Bits k → Bool) (t : Bits (k+1)) : Bool :=
  if t.1 = b then c t.2 else false

@[reducible] def normalize {A : Type} [DecidableEq A] (a : A) (b : Bool) (e : Port A → Port A) :
    Port A → Port A :=
  if b then e else conjugate (twist a) e

def placeMatch {A : Type} [DecidableEq A] (a : A) (b : Bool) (m : A → A) : Port A → Port A :=
  if b then extendMate m else crossedMate a m

theorem expand_place (k : Nat) (b : Bool) (c : Bits k → Bool) (e : Space (k+1) → Space (k+1)) :
    expand (k+1) (place k b c) e =
    (match lowerRow (normalize (last k) b e) with | none => false | some red => expand k c red) := by
  cases b
  · change (sumBits k (fun t => c t && projected (k+1) e (false,t)) ^^
      sumBits k (fun t => false && projected (k+1) e (true,t))) = _
    simp only [Bool.false_and, sumBits_zero, Bool.xor_false]
    cases h : lowerRow (conjugate (twist (last k)) e)
    · simp [projected, normalize, h, sumBits_zero]
    · simp [projected, normalize, h, expand]
  · change (sumBits k (fun t => false && projected (k+1) e (false,t)) ^^
      sumBits k (fun t => c t && projected (k+1) e (true,t))) = _
    simp only [Bool.false_and, sumBits_zero, Bool.false_xor]
    cases h : lowerRow e
    · simp [projected, normalize, h, sumBits_zero]
    · simp [projected, normalize, h, expand]

theorem placeConnect (k : Nat) (b : Bool) (m : Space k → Space k) (e : Space (k+1) → Space (k+1))
    (mi : ∀ x, m (m x) = x) (ei : ∀ x, e (e x) = x) (en : ∀ x, e x ≠ x) :
    MatchConnected (placeMatch (last k) b m) e (first (k+1)) ↔
      (match lowerRow (normalize (last k) b e) with | none => False | some red => MatchConnected red m (first k)) := by
  cases b
  · change MatchConnected (crossedMate (last k) m) e (.keep (first k)) ↔
      (match lowerRow (conjugate (twist (last k)) e) with
        | none => False | some red => MatchConnected red m (first k))
    have h := (matchConnected_comm (crossedMate (last k) m) e (.keep (first k))).trans
      (normalizedCrossedExterior (last k) (first k) e m (first_ne_last k))
    have q := @lowerRow_spec (Space k) (conjugate (twist (last k)) e) m (first k)
      (conjugate_involutive (twist_involutive (last k)) ei)
      (conjugate_nofix (twist_involutive (last k)) en) mi
    rw [h]
    cases hl : lowerRow (conjugate (twist (last k)) e) <;> rw [hl] at q <;> exact q
  · change MatchConnected (extendMate m) e (.keep (first k)) ↔
      (match lowerRow e with | none => False | some red => MatchConnected red m (first k))
    have q := @lowerRow_spec (Space k) e m (first k) ei en mi
    rw [matchConnected_comm (extendMate m) e (.keep (first k))]
    cases hl : lowerRow e <;> rw [hl] at q <;> exact q

theorem placeExpansion (k : Nat) (b : Bool) (m : Space k → Space k) (coeff : Bits k → Bool)
    (mi : ∀ x, m (m x) = x) (span : HasExpansion k m coeff) :
    HasExpansion (k+1) (placeMatch (last k) b m) (place k b coeff) := by
  intro e ei en
  rw [expand_place, placeConnect k b m e mi ei en]
  have normi : ∀ x, normalize (last k) b e (normalize (last k) b e x) = x := by
    cases b
    · exact conjugate_involutive (twist_involutive (last k)) ei
    · exact ei
  have normn : ∀ x, normalize (last k) b e x ≠ x := by
    cases b
    · exact conjugate_nofix (twist_involutive (last k)) en
    · exact en
  cases h : lowerRow (normalize (last k) b e) with
  | none => simp
  | some red =>
    rcases lowerRow_valid normi normn h with ⟨ri,rn⟩
    exact (matchConnected_comm _ _ _).trans (span red ri rn)

theorem xor_reassociate (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem sumBits_xor (k : Nat) (f g : Bits k → Bool) :
    sumBits k (fun p => f p ^^ g p) = (sumBits k f ^^ sumBits k g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumBits, ih]
    exact xor_reassociate _ _ _ _

theorem expand_xor (k : Nat) (b c : Bits k → Bool) (e : Space k → Space k) :
    expand k (fun t => b t ^^ c t) e = (expand k b e ^^ expand k c e) := by
  unfold expand
  rw [← sumBits_xor]
  apply sumBits_congr
  intro z
  change (((b z ^^ c z) && projected k e z) = ((b z && projected k e z) ^^ (c z && projected k e z)))
  cases b z <;> cases c z <;> cases projected k e z <;> rfl

theorem expand_zero (k : Nat) (e : Space k → Space k) :
    expand k (fun _ => false) e = false := by
  simp only [expand, Bool.false_and, sumBits_zero]

theorem exclusive_congr {P Q R S : Prop} (p : P ↔ R) (q : Q ↔ S) :
    Exclusive P Q ↔ Exclusive R S := by
  unfold Exclusive
  rw [p,q]

def branch (k : Nat) (b : Bool) (m : Space (k+1) → Space (k+1)) :
    Option (Space (k+1) → Space (k+1)) :=
  (lowerRow (normalize (last k) (!b) m)).map (placeMatch (last k) b)

def optionConnected {k : Nat} (m : Option (Space k → Space k)) (e : Space k → Space k) : Prop :=
  match m with
  | none => False
  | some q => MatchConnected q e (first k)

def LocalSplit (k : Nat) : Prop :=
  ∀ (m e : Space (k+1) → Space (k+1)),
    (∀ x, m (m x) = x) → (∀ x, m x ≠ x) →
    (∀ x, e (e x) = x) → (∀ x, e x ≠ x) →
    (MatchConnected m e (first (k+1)) ↔
      Exclusive (optionConnected (branch k false m) e) (optionConnected (branch k true m) e))

theorem span_from_localSplit (splits : ∀ k, LocalSplit k) (k : Nat) (m : Space k → Space k)
    (mi : ∀ x, m (m x) = x) (mn : ∀ x, m x ≠ x) :
    ∃ c, HasExpansion k m c := by
  induction k with
  | zero =>
    refine ⟨fun _ => true, ?_⟩
    intro e ei en
    change (MatchConnected m e (first 0) ↔ true = true)
    have con := (projectedCorrect 0 m () mi mn).mp rfl
    have ee : e = basis 0 () := by
      funext x
      change Fin 2 at x
      rcases (show ∀ x : Fin 2, x=0 ∨ x=1 from by decide +kernel) x with hx|hx
      · subst x
        rcases (show ∀ x : Fin 2, x=0 ∨ x=1 from by decide +kernel) (e (0:Fin 2)) with h|h
        · exact (en _ h).elim
        · exact h
      · subst x
        rcases (show ∀ x : Fin 2, x=0 ∨ x=1 from by decide +kernel) (e (1:Fin 2)) with h|h
        · exact h
        · exact (en _ h).elim
    rw [ee]
    exact ⟨fun _ => rfl, fun _ => con⟩
  | succ k ih =>
    have each (b : Bool) :
        ∃ c : Bits (k+1) → Bool, ∀ e : Space (k+1) → Space (k+1),
          (∀ x, e (e x) = x) → (∀ x, e x ≠ x) →
          (optionConnected (branch k b m) e ↔ expand (k+1) c e = true) := by
      let n := normalize (last k) (!b) m
      have ni : ∀ x, n (n x) = x := by
        cases b
        · exact mi
        · exact conjugate_involutive (twist_involutive (last k)) mi
      have nn : ∀ x, n x ≠ x := by
        cases b
        · exact mn
        · exact conjugate_nofix (twist_involutive (last k)) mn
      cases he : lowerRow n with
      | none =>
        refine ⟨fun _ => false, ?_⟩
        intro e ei en
        change (optionConnected ((lowerRow n).map _) e ↔ _)
        simp [he, Option.map_none, optionConnected, expand_zero]
      | some red =>
        rcases lowerRow_valid ni nn he with ⟨ri,rn⟩
        rcases ih red ri rn with ⟨c,hc⟩
        refine ⟨place k b c, ?_⟩
        intro e ei en
        change (optionConnected ((lowerRow n).map _) e ↔ _)
        rw [he]
        exact placeExpansion k b red c ri hc e ei en
    obtain ⟨u,hu⟩ := each false
    obtain ⟨v,hv⟩ := each true
    refine ⟨fun i => u i ^^ v i, ?_⟩
    intro e ei en
    rw [expand_xor, exclusiveBool]
    exact (splits k m e mi mn ei en).trans (exclusive_congr (hu e ei en) (hv e ei en))

#print axioms placeExpansion
#print axioms span_from_localSplit
end LocalMatching

namespace LocalMatching

def xorList {A : Type} (f : A → Bool) : List A → Bool
  | [] => false
  | m :: ms => f m ^^ xorList f ms

theorem expand_of_xorList {A : Type} (k : Nat) (coeff : A → Bits k → Bool) (e : Space k → Space k)
    (rows : List A) :
    expand k (fun u => xorList (fun m => coeff m u) rows) e =
      xorList (fun m => expand k (coeff m) e) rows := by
  induction rows with
  | nil => simp only [xorList, expand_zero]
  | cons m rows ih =>
    simp only [xorList, expand_xor, ih]

theorem xorList_true_has_true {A : Type} (f : A → Bool) (rows : List A)
    (h : xorList f rows = true) : ∃ m ∈ rows, f m = true := by
  induction rows with
  | nil => simp [xorList] at h
  | cons m rows ih =>
    by_cases hm : f m = true
    · exact ⟨m, by simp, hm⟩
    · have hf : f m = false := by cases hc : f m <;> simp_all
      have ht : xorList f rows = true := by simpa [xorList,hf] using h
      obtain ⟨z,hz,hztrue⟩ := ih ht
      exact ⟨z,List.mem_cons_of_mem _ hz,hztrue⟩

theorem xor_replacement_from_splits (splits : ∀ k, LocalSplit k) (k : Nat)
    (m e : Space k → Space k) (repl : List (Space k → Space k))
    (mi : ∀ x, m (m x) = x) (mn : ∀ x, m x ≠ x)
    (ei : ∀ x, e (e x) = x) (en : ∀ x, e x ≠ x)
    (valid : ∀ z ∈ repl, (∀ x, z (z x) = x) ∧ (∀ x, z x ≠ x))
    (checked : ∀ u, projected k m u = xorList (fun z => projected k z u) repl)
    (compatible : MatchConnected m e (first k)) :
    ∃ z ∈ repl, MatchConnected z e (first k) := by
  let coeff : (Space k → Space k) → Bits k → Bool := fun z u => projected k z (complement k u)
  have old : expand k (coeff m) e = true :=
    (factorization_of_span k m e mi mn ei en (span_from_localSplit splits k m mi mn)).mp compatible
  have eq : coeff m = fun u => xorList (fun z => coeff z u) repl := by
    funext u
    exact checked (complement k u)
  rw [eq, expand_of_xorList] at old
  obtain ⟨z,hz,hztrue⟩ := xorList_true_has_true _ _ old
  rcases valid z hz with ⟨zi,zn⟩
  exact ⟨z,hz,
    (factorization_of_span k z e zi zn ei en (span_from_localSplit splits k z zi zn)).mpr hztrue⟩

def Padded (A : Type) : Nat → Type
  | 0 => A
  | k+1 => Port (Padded A k)

def paddedRoot {A : Type} (r : A) : (k : Nat) → Padded A k
  | 0 => r
  | k+1 => .keep (paddedRoot r k)

def paddedMate {A : Type} (m : A → A) : (k : Nat) → Padded A k → Padded A k
  | 0 => m
  | k+1 => extendMate (paddedMate m k)

theorem paddedMateInvolutive {A : Type} (m : A → A) (hm : ∀ x, m (m x) = x) (k : Nat) :
    ∀ x, paddedMate m k (paddedMate m k x) = x := by
  induction k with
  | zero => exact hm
  | succ k ih => exact extendMate_involutive _ ih

theorem paddedIdentity {A : Type} (r : A) (m₁ m₂ m₃ : A → A)
    (i₁ : ∀ x, m₁ (m₁ x) = x) (i₂ : ∀ x, m₂ (m₂ x) = x) (i₃ : ∀ x, m₃ (m₃ x) = x)
    (seed : ∀ e : A → A, (∀ x, e (e x) = x) → (∀ x, e x ≠ x) →
      (MatchConnected m₁ e r ↔ Exclusive (MatchConnected m₂ e r) (MatchConnected m₃ e r))) :
    ∀ (k : Nat) (e : Padded A k → Padded A k), (∀ x, e (e x) = x) → (∀ x, e x ≠ x) →
      (MatchConnected (paddedMate m₁ k) e (paddedRoot r k) ↔
        Exclusive (MatchConnected (paddedMate m₂ k) e (paddedRoot r k))
                  (MatchConnected (paddedMate m₃ k) e (paddedRoot r k))) := by
  intro k
  induction k with
  | zero => exact seed
  | succ k ih =>
    intro e ei en
    apply liftCommonPairIdentity e (paddedRoot r k)
      (extendMate_involutive _ (paddedMateInvolutive _ i₁ k))
      (extendMate_involutive _ (paddedMateInvolutive _ i₂ k))
      (extendMate_involutive _ (paddedMateInvolutive _ i₃ k))
      rfl rfl rfl ei en
    have eq₁ : retainedMate (extendMate (paddedMate m₁ k)) = paddedMate m₁ k := funext (removeExtend _)
    have eq₂ : retainedMate (extendMate (paddedMate m₂ k)) = paddedMate m₂ k := funext (removeExtend _)
    have eq₃ : retainedMate (extendMate (paddedMate m₃ k)) = paddedMate m₃ k := funext (removeExtend _)
    rw [eq₁,eq₂,eq₃]
    exact ih

#print axioms xor_replacement_from_splits
#print axioms paddedIdentity
end LocalMatching

namespace LocalMatching

def encodeSpace : (k : Nat) → Space k → Fin (2*k+2)
  | 0, x => x
  | k+1, .keep x =>
    ⟨(encodeSpace k x).val, by have h := (encodeSpace k x).isLt; omega⟩
  | k+1, .left => ⟨2*k+2, by omega⟩
  | k+1, .right => ⟨2*k+3, by omega⟩

def decodeSpace : (k : Nat) → Fin (2*k+2) → Space k
  | 0, x => x
  | k+1, x =>
    if h : x.val < 2*k+2 then .keep (decodeSpace k ⟨x.val,h⟩)
    else if x.val = (2*k+2) then .left else .right

theorem decodeEncode (k : Nat) (x : Space k) : decodeSpace k (encodeSpace k x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases x with
    | keep y =>
      have h := (encodeSpace k y).isLt
      simp [decodeSpace, encodeSpace, h, ih]
    | left => simp [decodeSpace, encodeSpace]
    | right =>
      have ne : 2*k+3 ≠ 2*k+2 := by omega
      have h : ¬ (2*k+3 < 2*k+2) := by omega
      simp [decodeSpace, encodeSpace,h]

theorem encodeDecode (k : Nat) (x : Fin (2*k+2)) : encodeSpace k (decodeSpace k x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold decodeSpace
    split
    · case isTrue h =>
      apply Fin.ext
      have q := congrArg Fin.val (ih ⟨x.val,h⟩)
      simpa [encodeSpace] using q
    · case isFalse h =>
      split
      · case isTrue h₁ => apply Fin.ext; simpa [encodeSpace] using h₁.symm
      · case isFalse h₁ =>
        apply Fin.ext
        have hx := x.isLt
        change 2*k+3 = x.val
        omega

def fromLabelMate (k : Nat) (m : Fin (2*k+2) → Fin (2*k+2)) (x : Space k) : Space k :=
  decodeSpace k (m (encodeSpace k x))

def toLabelMate (k : Nat) (m : Space k → Space k) (x : Fin (2*k+2)) : Fin (2*k+2) :=
  encodeSpace k (m (decodeSpace k x))

theorem fromLabelMate_valid (k : Nat) (m : Fin (2*k+2) → Fin (2*k+2))
    (mi : ∀ x, m (m x) = x) (mn : ∀ x, m x ≠ x) :
    (∀ x, fromLabelMate k m (fromLabelMate k m x) = x) ∧ (∀ x, fromLabelMate k m x ≠ x) := by
  constructor
  · intro x; simp [fromLabelMate,encodeDecode,decodeEncode,mi]
  · intro x h
    have q := congrArg (encodeSpace k) h
    simp only [fromLabelMate,encodeDecode] at q
    exact mn _ q

theorem labelledConnectivity (k : Nat) (m e : Fin (2*k+2) → Fin (2*k+2))
    (r : Space k) :
    MatchConnected (fromLabelMate k m) (fromLabelMate k e) r ↔
      MatchConnected m e (encodeSpace k r) := by
  apply connectedRelabel (encodeSpace k) (decodeSpace k) (decodeEncode k) (encodeDecode k)
  intro x y
  have one (m : Fin (2*k+2) → Fin (2*k+2)) :
      fromLabelMate k m x = y ↔ m (encodeSpace k x) = encodeSpace k y := by
    constructor
    · intro h
      have h' := congrArg (encodeSpace k) h
      simpa only [fromLabelMate,encodeDecode] using h'
    · intro h
      simp [fromLabelMate,h,decodeEncode]
  rw [one,one]

theorem encodeFirst (k : Nat) : (encodeSpace k (first k)).val = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem projectedLabelledCorrect (k : Nat) (m : Fin (2*k+2) → Fin (2*k+2)) (b : Bits k)
    (mi : ∀ x, m (m x) = x) (mn : ∀ x, m x ≠ x) :
    projected k (fromLabelMate k m) b = true ↔ MatchConnected m (toLabelMate k (basis k b))
      (encodeSpace k (first k)) := by
  have valid := fromLabelMate_valid k m mi mn
  have h := projectedCorrect k (fromLabelMate k m) b valid.1 valid.2
  have eq : fromLabelMate k (toLabelMate k (basis k b)) = basis k b := by
    funext x
    simp [fromLabelMate,toLabelMate,decodeEncode]
  exact h.trans (by
    have q := labelledConnectivity k m (toLabelMate k (basis k b)) (first k)
    rw [eq] at q
    exact q)

#print axioms encodeDecode
#print axioms labelledConnectivity
#print axioms projectedLabelledCorrect
end LocalMatching

namespace LocalMatching

def vecMate {n : Nat} (values : List (Fin n)) (p : Fin n) : Fin n := (values[p.val]?).getD p

def fourMateA := vecMate ([1,0,3,2] : List (Fin 4))
def fourMateB := vecMate ([2,3,0,1] : List (Fin 4))
def fourMateC := vecMate ([3,2,1,0] : List (Fin 4))

def sixRimB : Pairs 6 := [(0,2),(1,3),(4,5)]
def sixRimC : Pairs 6 := [(1,2),(0,4),(3,5)]

def sixMateA := vecMate ([3,4,5,0,1,2] : List (Fin 6))
def sixMateB := vecMate ([2,3,0,1,5,4] : List (Fin 6))
def sixMateC := vecMate ([4,2,1,5,0,3] : List (Fin 6))

theorem rimSix_check :
    exterior6.all (fun e => row sixA e 0 == (row sixRimB e 0 ^^ row sixRimC e 0)) = true := by
  decide +kernel

theorem rimSix_stable : exterior6.all (fun e => [sixA,sixRimB,sixRimC].all (fun m =>
  decide (∀ x : Fin 6, mark (union m e) 0 7 x = mark (union m e) 0 6 x))) = true := by
  decide +kernel

theorem functionRow {n : Nat} (m q : Fin n → Fin n) (p : Pairs n) (r : Fin n)
    (h : ∀ x y, m x = y ↔ edge p x y = true) :
    MatchConnected m q r ↔ ConnectedWith p q r := by
  apply forall_congr'
  intro x
  apply Reach.congr
  intro a b
  rw [h]

theorem fourRimFunctionSeed (q : Fin 4 → Fin 4)
    (qi : ∀ x, q (q x) = x) (qn : ∀ x, q x ≠ x) :
    MatchConnected fourMateA q 0 ↔ Exclusive (MatchConnected fourMateB q 0) (MatchConnected fourMateC q 0) := by
  have a : ∀ x y, fourMateA x = y ↔ edge fourA x y = true := by decide +kernel
  have b : ∀ x y, fourMateB x = y ↔ edge fourB x y = true := by decide +kernel
  have c : ∀ x y, fourMateC x = y ↔ edge fourC x y = true := by decide +kernel
  rw [functionRow _ _ _ _ a, functionRow _ _ _ _ b, functionRow _ _ _ _ c]
  exact four_identity q qi qn

theorem sixRimFunctionSeed (q : Fin 6 → Fin 6)
    (qi : ∀ x, q (q x) = x) (qn : ∀ x, q x ≠ x) :
    MatchConnected sixMateA q 0 ↔ Exclusive (MatchConnected sixMateB q 0) (MatchConnected sixMateC q 0) := by
  have a : ∀ x y, sixMateA x = y ↔ edge sixA x y = true := by decide +kernel
  have b : ∀ x y, sixMateB x = y ↔ edge sixRimB x y = true := by decide +kernel
  have c : ∀ x y, sixMateC x = y ↔ edge sixRimC x y = true := by decide +kernel
  rw [functionRow _ _ _ _ a, functionRow _ _ _ _ b, functionRow _ _ _ _ c]
  exact arbitraryExteriorRule sixA sixRimB sixRimC q 0 qi qn rimSix_check rimSix_stable

theorem paddedFourRim :
    ∀ (k : Nat) (e : Padded (Fin 4) k → Padded (Fin 4) k),
      (∀ x, e (e x) = x) → (∀ x, e x ≠ x) →
      (MatchConnected (paddedMate fourMateA k) e (paddedRoot 0 k) ↔
        Exclusive (MatchConnected (paddedMate fourMateB k) e (paddedRoot 0 k))
                  (MatchConnected (paddedMate fourMateC k) e (paddedRoot 0 k))) :=
  paddedIdentity 0 fourMateA fourMateB fourMateC (by decide +kernel) (by decide +kernel)
    (by decide +kernel) fourRimFunctionSeed

theorem paddedSixRim :
    ∀ (k : Nat) (e : Padded (Fin 6) k → Padded (Fin 6) k),
      (∀ x, e (e x) = x) → (∀ x, e x ≠ x) →
      (MatchConnected (paddedMate sixMateA k) e (paddedRoot 0 k) ↔
        Exclusive (MatchConnected (paddedMate sixMateB k) e (paddedRoot 0 k))
                  (MatchConnected (paddedMate sixMateC k) e (paddedRoot 0 k))) :=
  paddedIdentity 0 sixMateA sixMateB sixMateC (by decide +kernel) (by decide +kernel)
    (by decide +kernel) sixRimFunctionSeed

#print axioms paddedFourRim
#print axioms paddedSixRim
end LocalMatching

namespace LocalMatching

theorem xorList_map {A B : Type} (f : B → Bool) (g : A → B) (w : List A) :
    xorList f (w.map g) = xorList (fun x => f (g x)) w := by
  induction w with
  | nil => rfl
  | cons h t ih => simp [xorList,ih]

theorem xor_labelled_replacement (splits : ∀ k, LocalSplit k) (k : Nat)
    (m e : Fin (2*k+2) → Fin (2*k+2))
    (repl : List (Fin (2*k+2) → Fin (2*k+2)))
    (mi : ∀ x, m (m x) = x) (mn : ∀ x, m x ≠ x)
    (ei : ∀ x, e (e x) = x) (en : ∀ x, e x ≠ x)
    (valid : ∀ z ∈ repl, (∀ x, z (z x) = x) ∧ (∀ x, z x ≠ x))
    (checked : ∀ u, projected k (fromLabelMate k m) u =
      xorList (fun z => projected k (fromLabelMate k z) u) repl)
    (compatible : MatchConnected m e ⟨0,by omega⟩) :
    ∃ z ∈ repl, MatchConnected z e ⟨0,by omega⟩ := by
  have eq₀ : encodeSpace k (first k) = ⟨0,by omega⟩ := Fin.ext (encodeFirst k)
  have M := fromLabelMate_valid k m mi mn
  have E := fromLabelMate_valid k e ei en
  let R := repl.map (fromLabelMate k)
  have V : ∀ z ∈ R, (∀ x, z (z x) = x) ∧ (∀ x, z x ≠ x) := by
    intro z hz
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hz
    exact fromLabelMate_valid k l (valid l hl).1 (valid l hl).2
  have mapList (u : Bits k) :
       xorList (fun z => projected k z u) R =
        xorList (fun z => projected k (fromLabelMate k z) u) repl := by
    exact xorList_map _ _ repl
  have C := (labelledConnectivity k m e (first k)).mpr (eq₀.symm ▸ compatible)
  obtain ⟨z,hz,hc⟩ := xor_replacement_from_splits splits k (fromLabelMate k m) (fromLabelMate k e)
    R M.1 M.2 E.1 E.2 V (fun u => by rw [mapList]; exact checked u) C
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  exact ⟨v,hv, eq₀ ▸ (labelledConnectivity k v e (first k)).mp hc⟩

#print axioms xor_labelled_replacement
end LocalMatching
