import Std

namespace LiteralFour

inductive Tree where
  | leaf (mark : Fin 4)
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

def port (m : Fin 4) (c : Color) : BitVec 8 :=
  BitVec.ofNat 8 ((c.val+1) <<< (2*m.val))

inductive Flows : Tree → Color → BitVec 8 → Prop
  | leaf (m : Fin 4) (c : Color) : Flows (.leaf m) c (port m c)
  | fork {l r : Tree} {a b c : Color} {x y : BitVec 8}
      (hl : Flows l a x) (hr : Flows r b y) (ha : a ≠ c) (hb : b ≠ c) (hab : a ≠ b) :
      Flows (.fork l r) c (x ^^^ y)

def profiles : Tree → Color → List (BitVec 8)
  | .leaf m, c => [port m c]
  | .fork l r, c =>
    palette.flatMap fun a => palette.flatMap fun b =>
      if a ≠ c ∧ b ≠ c ∧ a ≠ b then
        (profiles l a).flatMap fun x => (profiles r b).map fun y => x ^^^ y
      else []

theorem flow_in_profiles {t c x} (h : Flows t c x) : x ∈ profiles t c := by
  induction h with
  | leaf => simp [profiles]
  | @fork l r a b c x y hl hr ha hb hab ihl ihr =>
    simp only [profiles]
    apply List.mem_flatMap.mpr ⟨a,mem_palette a,?_⟩
    apply List.mem_flatMap.mpr ⟨b,mem_palette b,?_⟩
    have hs : a ≠ c ∧ b ≠ c ∧ a ≠ b := ⟨ha,hb,hab⟩
    simp only [if_pos hs]
    exact List.mem_flatMap.mpr ⟨x,ihl,List.mem_map.mpr ⟨y,ihr,rfl⟩⟩

local notation "L" => Tree.leaf
local infixr:60 " ⋈ " => Tree.fork

def a : Tree := (((L 0 ⋈ L 3) ⋈ L 1) ⋈ ((L 1 ⋈ L 3) ⋈ L 0)) ⋈ L 3
def b : Tree := ((L 1 ⋈ L 2) ⋈ (L 0 ⋈ L 2)) ⋈ L 2

def conflict (t u : Tree) : Bool :=
  palette.any fun c => (profiles t c).any fun x => (profiles u c).contains x

theorem literal_no_common : conflict a b = false := by decide +kernel

theorem literal_no_flow :
    ¬ ∃ (c : Color) (x : BitVec 8), Flows a c x ∧ Flows b c x := by
  rintro ⟨c,x,ha,hb⟩
  have h : conflict a b = true :=
    List.any_eq_true.mpr ⟨c, mem_palette c,
      List.any_eq_true.mpr ⟨x, flow_in_profiles ha, by simpa using flow_in_profiles hb⟩⟩
  rw [literal_no_common] at h
  contradiction

def different (p q : Bool) : Nat := if p = q then 0 else 1

def dest (mask : Nat) (i : Fin 4) : Bool := mask.testBit i.val

/-- Costs below the root; leaves have their prescribed mark's side. -/
inductive Cut (mask : Nat) : Tree → Bool → Nat → Prop
  | leaf (i : Fin 4) : Cut mask (.leaf i) (dest mask i) 0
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

theorem literal_cut_values : (List.range 16).map value =
    [0,3,3,5,3,4,4,3,3,4,4,3,5,3,3,0] := by decide +kernel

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
end LiteralFour
