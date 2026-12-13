import Std

namespace Order57CleanHex

def ring : List Nat := [0,1,2,3,9,6]
def wing : List Nat := [5,7,8,4,17,12]

def Port (v : Nat) : Prop := v=15 ∨ v=16 ∨ v=18
def L1 (E : Nat → Nat → Prop) (v : Nat) : Prop :=
  v ∉ ring ∧ ∃ u ∈ ring, E u v
def L2 (E : Nat → Nat → Prop) (v : Nat) : Prop :=
  v ∉ ring ∧ ¬ L1 E v ∧ ∃ u, L1 E u ∧ E u v

/-- No loops, and adjacency counted at a center has at most three
distinct neighbors: any list of four neighbors contains a repetition. -/
def AtMostThree (E : Nat → Nat → Prop) (u : Nat) : Prop :=
  ∀ a b c d : Nat, E u a → E u b → E u c → E u d →
    a=b ∨ a=c ∨ b=c ∨ d=a ∨ d=b ∨ d=c

def Tripod (E : Nat → Nat → Prop) (u a b c : Nat) : Prop :=
  E u a ∧ E u b ∧ E u c

theorem saturate {E : Nat → Nat → Prop} {u a b c : Nat}
    (cap : AtMostThree E u) (abc : Tripod E u a b c)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    ∀ v, E u v ↔ v=a ∨ v=b ∨ v=c := by
  intro v
  constructor
  · intro h
    have h4 := cap a b c v abc.1 abc.2.1 abc.2.2 h
    rcases h4 with h4 | h4 | h4 | h4 | h4 | h4
    · exact False.elim (hab h4)
    · exact False.elim (hac h4)
    · exact False.elim (hbc h4)
    · exact Or.inl h4
    · exact Or.inr (Or.inl h4)
    · exact Or.inr (Or.inr h4)
  · intro h
    rcases h with rfl | rfl | rfl
    · exact abc.1
    · exact abc.2.1
    · exact abc.2.2

/-- This exact local profile includes all six cycle edges and excludes
every chord. Each third neighbor is outside the cycle and unique. -/
def HexProfile (E : Nat → Nat → Prop) : Prop :=
  (∀ v, E 0 v ↔ v=6 ∨ v=1 ∨ v=5) ∧
  (∀ v, E 1 v ↔ v=0 ∨ v=2 ∨ v=7) ∧
  (∀ v, E 2 v ↔ v=1 ∨ v=3 ∨ v=8) ∧
  (∀ v, E 3 v ↔ v=2 ∨ v=9 ∨ v=4) ∧
  (∀ v, E 9 v ↔ v=3 ∨ v=6 ∨ v=17) ∧
  (∀ v, E 6 v ↔ v=9 ∨ v=0 ∨ v=12)

theorem first_shell {E : Nat → Nat → Prop} (h : HexProfile E) (v : Nat) :
    L1 E v ↔ v ∈ wing := by
  rcases h with ⟨h0,h1,h2,h3,h9,h6⟩
  constructor
  · rintro ⟨hn,u,hu,he⟩
    simp [ring] at hn hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [h0,h1,h2,h3,h9,h6] at he
    all_goals simp [wing]
    all_goals omega
  · intro hv
    simp [wing] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,0,by decide,(h0 _).mpr (Or.inr (Or.inr rfl))⟩
    · exact ⟨by decide,1,by decide,(h1 _).mpr (Or.inr (Or.inr rfl))⟩
    · exact ⟨by decide,2,by decide,(h2 _).mpr (Or.inr (Or.inr rfl))⟩
    · exact ⟨by decide,3,by decide,(h3 _).mpr (Or.inr (Or.inr rfl))⟩
    · exact ⟨by decide,9,by decide,(h9 _).mpr (Or.inr (Or.inr rfl))⟩
    · exact ⟨by decide,6,by decide,(h6 _).mpr (Or.inr (Or.inr rfl))⟩

theorem transfer
    (E : Nat → Nat → Prop) (symm : ∀ a b, E a b → E b a)
    (_loopless : ∀ a, ¬ E a a)
    (cap : ∀ u ∈ ring, AtMostThree E u)
    (p0 : Tripod E 0 6 1 5) (p1 : Tripod E 1 0 2 7)
    (p2 : Tripod E 2 1 3 8) (p3 : Tripod E 3 2 9 4)
    (p9 : Tripod E 9 3 6 17) (p6 : Tripod E 6 9 0 12)
    (ear : E 5 4) (port15 : E 15 8) (port16 : E 16 8)
    (port18 : ∀ u, E 18 u ↔ u=10 ∨ u=20) :
    HexProfile E ∧
    (∀ v, L1 E v ↔ v ∈ wing) ∧
    (∀ v, Port v → v ∉ ring ∧ ¬ L1 E v) ∧
    (L1 E 5 ∧ L1 E 4 ∧ E 5 4) ∧
    (∀ v, (Port v ∧ L2 E v) ↔ v=15 ∨ v=16) := by
  have profile : HexProfile E :=
    ⟨saturate (cap 0 (by decide)) p0 (by decide) (by decide) (by decide),
     saturate (cap 1 (by decide)) p1 (by decide) (by decide) (by decide),
     saturate (cap 2 (by decide)) p2 (by decide) (by decide) (by decide),
     saturate (cap 3 (by decide)) p3 (by decide) (by decide) (by decide),
     saturate (cap 9 (by decide)) p9 (by decide) (by decide) (by decide),
     saturate (cap 6 (by decide)) p6 (by decide) (by decide) (by decide)⟩
  have lay := first_shell profile
  have clean (v : Nat) (hv : Port v) : v ∉ ring ∧ ¬ L1 E v := by
    rw [lay]
    rcases hv with rfl | rfl | rfl <;> decide
  refine ⟨profile,lay,clean,⟨(lay _).mpr (by decide),(lay _).mpr (by decide),ear⟩,?_⟩
  intro v
  constructor
  · rintro ⟨hp,_,_,u,hu,he⟩
    rcases hp with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have he' := (port18 u).mp (symm u 18 he)
      have hw := (lay u).mp hu
      rcases he' with rfl | rfl
      · exact False.elim ((by decide : 10 ∉ wing) hw)
      · exact False.elim ((by decide : 20 ∉ wing) hw)
  · intro h
    have hc : Port v := by
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    have ⟨hn,hh⟩ := clean v hc
    refine ⟨hc,hn,hh,8,(lay 8).mpr (by decide),?_⟩
    rcases h with rfl | rfl
    · exact symm 15 8 port15
    · exact symm 16 8 port16

#print axioms transfer
end Order57CleanHex
