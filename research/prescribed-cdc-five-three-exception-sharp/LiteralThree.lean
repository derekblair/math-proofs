import Std

namespace LiteralThree

inductive Tree where
  | leaf (mark : Fin 5)
  | fork (l r : Tree)

abbrev Color := Fin 3

def palette : List Color := [0,1,2]

theorem mem_palette (c : Color) : c ∈ palette := by
  have h : c = 0 ∨ c = 1 ∨ c = 2 := by
    have hlt := c.isLt
    have hv : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases hv with h|h|h
    · exact Or.inl (Fin.eq_of_val_eq h)
    · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
    · exact Or.inr (Or.inr (Fin.eq_of_val_eq h))
  simpa [palette] using h

def port (m : Fin 5) (c : Color) : BitVec 10 :=
  BitVec.ofNat 10 ((c.val+1) <<< (2*m.val))

inductive Flows : Tree → Color → BitVec 10 → Prop
  | leaf (m : Fin 5) (c : Color) : Flows (.leaf m) c (port m c)
  | fork {l r : Tree} {a b c : Color} {x y : BitVec 10}
      (hl : Flows l a x) (hr : Flows r b y) (ha : a ≠ c) (hb : b ≠ c) (hab : a ≠ b) :
      Flows (.fork l r) c (x ^^^ y)

def compact : List (BitVec 10) → List (BitVec 10)
  | [] => []
  | x::xs =>
    let t := compact xs
    if t.contains x then t else x::t

theorem mem_compact (x : BitVec 10) (xs : List (BitVec 10)) :
    x ∈ compact xs ↔ x ∈ xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons a as ih =>
    simp only [compact]
    split
    · rename_i h
      have ha₀ : a ∈ compact as := by simpa using h
      have ha : a ∈ as := (ih a).mp ha₀
      constructor
      · intro hx
        exact List.mem_cons_of_mem a ((ih x).mp hx)
      · intro hx
        rcases List.mem_cons.mp hx with he|he
        · subst x
          exact (ih a).mpr ha
        · exact (ih x).mpr he
    · simp only [List.mem_cons, ih]

def profiles : Tree → Color → List (BitVec 10)
  | .leaf m, c => [port m c]
  | .fork l r, c =>
    compact <| palette.flatMap fun a => palette.flatMap fun b =>
      if a ≠ c ∧ b ≠ c ∧ a ≠ b then
        (profiles l a).flatMap fun x => (profiles r b).map fun y => x ^^^ y
      else []

theorem flow_in_profiles {t c x} (h : Flows t c x) : x ∈ profiles t c := by
  induction h with
  | leaf => simp [profiles]
  | @fork l r a b c x y hl hr ha hb hab ihl ihr =>
    simp only [profiles, mem_compact]
    apply List.mem_flatMap.mpr ⟨a,mem_palette a,?_⟩
    apply List.mem_flatMap.mpr ⟨b,mem_palette b,?_⟩
    have hs : a ≠ c ∧ b ≠ c ∧ a ≠ b := ⟨ha,hb,hab⟩
    simp only [if_pos hs]
    exact List.mem_flatMap.mpr ⟨x,ihl,List.mem_map.mpr ⟨y,ihr,rfl⟩⟩

local notation "L" => Tree.leaf
local infixr:60 " ⋈ " => Tree.fork

def a : Tree := ((((((L 4 ⋈ L 0) ⋈ L 2) ⋈ ((L 2 ⋈ L 0) ⋈ L 4)) ⋈ (L 4 ⋈ L 2)) ⋈ L 0) ⋈ L 3)
def b : Tree := (((((L 3 ⋈ L 1) ⋈ L 2) ⋈ ((L 2 ⋈ L 1) ⋈ L 3)) ⋈ L 1) ⋈ L 0)

def conflict (t u : Tree) : Bool :=
  palette.any fun c => (profiles t c).any fun x => (profiles u c).contains x

theorem literal_no_common : conflict a b = false := by decide +kernel

theorem literal_no_flow :
    ¬ ∃ (c : Color) (x : BitVec 10), Flows a c x ∧ Flows b c x := by
  rintro ⟨c,x,ha,hb⟩
  have h : conflict a b = true :=
    List.any_eq_true.mpr ⟨c, mem_palette c,
      List.any_eq_true.mpr ⟨x, flow_in_profiles ha, by simpa using flow_in_profiles hb⟩⟩
  rw [literal_no_common] at h
  contradiction

def different (p q : Bool) : Nat := if p = q then 0 else 1

def dest (mask : Nat) (i : Fin 5) : Bool := mask.testBit i.val

/-- Costs below the root; leaves have their prescribed mark's side. -/
inductive Cut (mask : Nat) : Tree → Bool → Nat → Prop
  | leaf (i : Fin 5) : Cut mask (.leaf i) (dest mask i) 0
  | fork {l r : Tree} {p q : Bool} {x y : Nat} (c : Bool)
      (hl : Cut mask l p x) (hr : Cut mask r q y) :
      Cut mask (.fork l r) c (x+y+different c p+different c q)

def attached (mask : Nat) : Tree → Bool → Nat
  | .leaf i, p => different p (dest mask i)
  | .fork l r, p =>
    min (attached mask l false + attached mask r false + different p false)
        (attached mask l true + attached mask r true + different p true)

theorem attached_lower {m t c k} (h : Cut m t c k) (p : Bool) :
    attached m t p ≤ k + different p c := by
  induction h generalizing p with
  | leaf => simp [attached]
  | @fork l r u v x y c hl hr ihl ihr =>
    have e := ihl c
    have f := ihr c
    cases c
    · exact Nat.le_trans (Nat.min_le_left ..) (by omega)
    · exact Nat.le_trans (Nat.min_le_right ..) (by omega)

def value (m : Nat) : Nat :=
  min (attached m a false + attached m b false)
      (attached m a true + attached m b true)

theorem literal_cut_values : (List.range 32).map value =
    [0, 4, 3, 7, 5, 7, 6, 6, 3, 6, 4, 5, 7, 6, 5, 3, 3, 5, 6, 7, 5, 4, 6, 3, 6, 6, 7, 5, 7, 3, 4, 0] := by decide +kernel

def GluedCut (m : Nat) (n : Nat) : Prop :=
  ∃ p q x y, Cut m a p x ∧ Cut m b q y ∧ n = x+y+different p q

theorem cut_lower {m n} (h : GluedCut m n) : value m ≤ n := by
  obtain ⟨p,q,x,y,hx,hy,rfl⟩ := h
  have e := attached_lower hx p
  have f := attached_lower hy p
  have emp : different p p = 0 := by simp [different]
  cases p
  · exact Nat.le_trans (Nat.min_le_left ..) (by omega)
  · exact Nat.le_trans (Nat.min_le_right ..) (by omega)

#print axioms literal_no_flow
#print axioms literal_cut_values
#print axioms cut_lower
end LiteralThree
