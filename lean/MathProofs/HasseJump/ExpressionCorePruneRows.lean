import MathProofs.HasseJump.ExpressionForestExact
import MathProofs.HasseJump.ExpressionSaturateMinimum

/-! # Removing a leaf or one member of an equal pair of induced rows

Test both directions in the chosen reading. The numerical scan keeps
the original cover matrix even after several vertices disappear.
-/

namespace HasseJump.Clique.Search.Cores.Prune
open HasseTreedepth Param Finset
open Profiles (target)
open Woods (live mem_live)

variable (d : Bool) (p : Poset)

def Same (s : Finset (Fin p.code.N)) (x y : Fin p.code.N) :=
  ∀ z ∈ s, (target d p x z ↔ target d p y z) ∧ (target d p z x ↔ target d p z y)

def Removable (s : Finset (Fin p.code.N)) (x : Fin p.code.N) :=
  (∀ y ∈ s, ∀ z ∈ s, HasseAdj p.code.rel x y → HasseAdj p.code.rel x z → y = z) ∨
    ∃ y ∈ s, x ≠ y ∧ Same d p s x y

def Hereditary := ∀ s : Finset (Fin p.code.N), s.Nonempty → ∃ x ∈ s, Removable d p s x

def Thin : List (Fin p.code.N) → Prop
  | [] => True
  | x :: xs => Removable d p (x :: xs).toFinset x ∧ Thin xs

def arc (x y : ℕ) :=
  let g := coverRows p.code
  Coded.both d (entry g x y) (entry g y x)

def agrees (x y z : ℕ) :=
  decide (arc d p x z = arc d p y z) && decide (arc d p z x = arc d p z y)

def equalPair (xs : List ℕ) (x y : ℕ) :=
  !decide (x = y) && xs.all (agrees d p x y)

def mates (xs : List ℕ) (x : ℕ) := xs.filter (equalPair d p xs x)

def choices (gone : List ℕ) := (live p gone).filter fun x =>
  Woods.leaf p gone x || decide (0 < (mates d p (live p gone) x).length)

def advance (gone : List ℕ) :=
  let cs := choices d p gone
  bif decide (0 < cs.length) then gone ++ [cs.getD 0 0] else gone

def order := (advance d p)^[p.code.N] []

def passes := decide ((order d p).length = p.code.N)

def remaining (gone : List ℕ) := univ.filter fun x : Fin p.code.N => x.val ∉ gone

theorem mem_remaining (gone : List ℕ) (x : Fin p.code.N) :
    x ∈ remaining p gone ↔ x.val ∉ gone := by simp [remaining]

theorem agrees_iff (x y z : Fin p.code.N) :
    agrees d p x.val y.val z.val = true ↔
      (target d p x z ↔ target d p y z) ∧ (target d p z x ↔ target d p z y) := by
  have bit (u v : Fin p.code.N) : arc d p u.val v.val = true ↔ target d p u v :=
    Saturated.reflects d p u v
  have eq (a b : Bool) : decide (a = b) = true ↔ (a = true ↔ b = true) := by
    cases a <;> cases b <;> decide
  simp only [agrees,Bool.and_eq_true,eq,bit]

theorem mem_mates {xs : List ℕ} {s : Finset (Fin p.code.N)}
    (rep : ∀ i, i ∈ xs ↔ ∃ y ∈ s, y.val = i) (x : Fin p.code.N) (i : ℕ) :
    i ∈ mates d p xs x.val ↔ ∃ y ∈ s, y.val = i ∧ x ≠ y ∧ Same d p s x y := by
  rw [mates,List.mem_filter,rep,equalPair,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,List.all_eq_true]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,ne,h⟩
    refine ⟨y,hy,rfl,fun e => ne (congrArg Fin.val e),fun z hz => ?_⟩
    exact (agrees_iff d p x y z).mp (h z.val ((rep _).mpr ⟨z,hz,rfl⟩))
  · rintro ⟨y,hy,rfl,ne,h⟩
    refine ⟨⟨y,hy,rfl⟩,fun e => ne (Fin.ext e),fun j hj => ?_⟩
    obtain ⟨z,hz,rfl⟩ := (rep _).mp hj
    exact (agrees_iff d p x y z).mpr (h z hz)

theorem mem_choices (gone : List ℕ) (x : Fin p.code.N) :
    x.val ∈ choices d p gone ↔
      x ∈ remaining p gone ∧ Removable d p (remaining p gone) x := by
  have rep (i : ℕ) : i ∈ live p gone ↔ ∃ y ∈ remaining p gone, y.val = i := by
    rw [mem_live]
    exact ⟨fun ⟨lt,h⟩ => ⟨⟨i,lt⟩,(mem_remaining p gone _).mpr h,rfl⟩, by
      rintro ⟨y,h,rfl⟩
      exact ⟨y.isLt,(mem_remaining p gone y).mp h⟩⟩
  have pair : 0 < (mates d p (live p gone) x.val).length ↔
      ∃ y ∈ remaining p gone, x ≠ y ∧ Same d p (remaining p gone) x y := by
    rw [List.length_pos_iff_exists_mem]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨y,hy,_,e⟩ := (mem_mates d p rep x i).mp hi
      exact ⟨y,hy,e⟩
    · rintro ⟨y,hy,e⟩
      exact ⟨_,(mem_mates d p rep x y.val).mpr ⟨y,hy,rfl,e⟩⟩
  simp only [choices,List.mem_filter,mem_live,x.isLt,true_and,Bool.or_eq_true,
    Woods.leaf_iff,decide_eq_true_eq,pair,Removable,mem_remaining]

theorem obstructed (gone : List ℕ) (short : gone.length < p.code.N)
    (stuck : choices d p gone = []) :
    (remaining p gone).Nonempty ∧ ∀ x ∈ remaining p gone, ¬ Removable d p (remaining p gone) x := by
  constructor
  · by_contra empty
    have sub : Finset.range p.code.N ⊆ gone.toFinset := by
      intro i hi
      apply List.mem_toFinset.mpr
      by_contra absent
      let x : Fin p.code.N := ⟨i,Finset.mem_range.mp hi⟩
      exact empty ⟨x,(mem_remaining p gone _).mpr absent⟩
    have le := (card_le_card sub).trans (List.toFinset_card_le gone)
    rw [card_range] at le
    exact short.not_ge le
  · intro x hx ok
    have bad := (mem_choices d p gone x).mpr ⟨hx,ok⟩
    rw [stuck] at bad
    contradiction

end HasseJump.Clique.Search.Cores.Prune
