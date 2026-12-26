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
