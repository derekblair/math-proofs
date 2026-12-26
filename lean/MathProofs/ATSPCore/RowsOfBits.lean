import MathProofs.ATSPCore.Tools

/-! Boolean reductions on arrays and variable-length state keys.
The equality primitive is a conjunction of tests of individual bits. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def conjunction (r s : Run Bool) :=
  r.seq 1 fun x => s.seq 1 fun y => (⟨x && y,1,1⟩ : Run Bool)

structure Checks (r : Run Bool) (P : Prop) (t : ℕ) : Prop where
  valid : r.value = true ↔ P
  cost : r.ticks ≤ t
  room : r.peak ≤ t

variable {r s : Run Bool} {P Q : Prop}

lemma Checks.more (h : Checks r P t) (le : t ≤ u) : Checks r P u :=
  ⟨h.valid,h.cost.trans le,h.room.trans le⟩

lemma Checks.congr (h : Checks r P t) (eq : P ↔ Q) : Checks r Q t :=
  ⟨h.valid.trans eq,h.cost,h.room⟩

lemma Checks.both (h : Checks r P t) (g : Checks s Q u) :
    Checks (conjunction r s) (P ∧ Q) (t+u+3) := by
  obtain ⟨a,c,d⟩ := h
  obtain ⟨z,e,f⟩ := g
  constructor <;> simp only [conjunction,Run.seq]
  · simp [a,z]
  · omega
  omega

def allBits (f : X → Bool) : List X → Run Bool
  | [] => ⟨true,1,1⟩
  | x::l => conjunction ⟨f x,1,1⟩ (allBits f l)

lemma allBits_ok (f : X → Bool) (l : List X) :
    Checks (allBits f l) (∀ i ∈ l, f i = true) (4*l.length+1) := by
  induction l with
  | nil => exact ⟨by simp [allBits],le_rfl,le_rfl⟩
  | cons x l ih =>
    have h : Checks ⟨f x,1,1⟩ (f x = true) 1 := ⟨Iff.rfl,le_rfl,le_rfl⟩
    exact ((h.both ih).more (show _ ≤ 4*(x::l).length+1 by simp; omega)).congr (by simp)

variable [Fintype V]
local notation "v" => Fintype.card V

def oneHot (x i : V) := decide (x = i)

def same (x y : V) :=
  allBits (fun i => oneHot x i == oneHot y i) univ.toList

theorem same_ok (x y : V) : Checks (same x y) (x = y) (4*v+1) := by
  have h := allBits_ok (fun i => oneHot x i == oneHot y i) univ.toList
  rw [length_toList,card_univ] at h
  apply h.congr
  constructor
  · intro g
    simpa [oneHot] using g y (by simp)
  rintro rfl
  simp

def keyCheck : List (V × V) → List (V × V) → Run Bool
  | [], [] => ⟨true,1,1⟩
  | (i,j)::l, (x,y)::r =>
      conjunction (conjunction (same i x) (same j y)) (keyCheck l r)
  | _, _ => ⟨false,1,1⟩

theorem key_ok (l r : List (V × V)) :
    Checks (keyCheck l r) (l = r) (l.length*(8*v+8)+1) := by
  induction l generalizing r with
  | nil =>
    cases r <;> exact ⟨by simp [keyCheck],by simp [keyCheck],by simp [keyCheck]⟩
  | cons e l ih =>
    obtain ⟨i,j⟩ := e
    rcases r with _|⟨⟨x,y⟩,r⟩
    · exact ⟨by simp [keyCheck],by simp [keyCheck],by simp [keyCheck]⟩
    rw [keyCheck,List.length_cons,Nat.succ_mul]
    have g := ((same_ok i x).both (same_ok j y)).both (ih r)
    exact (g.more (by omega)).congr (by simp)

end ATSPCore.Meter
