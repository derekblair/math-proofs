import MathProofs.HasseJump.SlotTests
import MathProofs.HasseJump.StackStep

/-! # Reading normalized ranks and testing views on a supplied support -/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open Extrema Sheets SignedBags HasseTreedepth Param
open CountProgram.Targets (pts_classCount)
open Frontier.Transfer.Traversal (pts_tail)
open scoped Classical

variable {M : CostModel} {A B : Type} [Code A] [Code B]
  {X : A → Pins} {F : A → Token → ℕ} {P : A → Token → Prop}

def LevelCost (M : CostModel) (F : A → Token → ℕ) :=
  PTS M fun z : A × Token => F z.1 z.2

theorem LevelCost.read (h : LevelCost M F) {g : B → A} {j : B → Token}
    (u : PTS M g) (v : PTS M j) : PTS M fun b => F (g b) (j b) :=
  (u.pair v).comp h

theorem LevelCost.pull (h : LevelCost M F) {g : B → A} (u : PTS M g) :
    LevelCost M fun b => F (g b) :=
  h.read (pts_up u) PTS.snd

theorem LevelCost.values (h : LevelCost M F) {xs : A → List Token} (l : PTS M xs) :
    PTS M fun a => (xs a).map (F a) := PTS.map₂ l h

theorem LevelCost.classes (h : LevelCost M F) (s : PTS M fun a => tokens (X a)) :
    PTS M fun a => ((X a).image (F a)).card := by
  refine ((h.values s).comp pts_classCount).of_eq fun a => ?_
  rw [CountProgram.Targets.classCount_eq]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_image,List.mem_toFinset,List.mem_map,token_mem]

theorem LevelCost.compressRank (h : LevelCost M F) (s : PTS M fun a => tokens (X a)) :
    LevelCost M fun a => rank (compress (X a) (F a)) := by
  have l := h.values s
  have value : PTS M fun z : A × Token => F z.1 z.2 := h
  have less : PTS M fun z : A × Token =>
      lower ((tokens (X z.1)).map (F z.1)) (F z.1 z.2) :=
    (PTS.filter₂ (P := fun z y => decide (y < F z.1 z.2))
      (pts_up l) (PTS.lt' PTS.snd (pts_up value))).comp pts_classCount
  have mem : Check M fun z : A × Token => z.2 ∈ X z.1 :=
    Check.mem (X := fun z => X z.1) (pts_up s) PTS.snd
  unfold LevelCost
  refine (mem.branch less (PTS.const 0)).of_eq fun z => ?_
  by_cases m : z.2 ∈ X z.1
  · rw [ite_eq_left m,lower_rank (token_set _) _ m]
  · rw [ite_eq_right m]
    change SignedBags.rank (compress (X z.1) (F z.1)) z.2 = 0
    rw [SignedBags.rank,dite_eq_right m]

structure Readable (M : CostModel) (S : A → View Colour) : Prop where
  level : LevelCost M fun a => (S a).1
  free : Check M fun z : A × Token => (S z.1).2 z.2

variable {S : A → View Colour}

theorem Readable.pull (h : Readable M S) {g : B → A} (u : PTS M g) :
    Readable M fun b => S (g b) :=
  ⟨h.level.pull u,h.free.pull ((pts_up u).pair PTS.snd)⟩

theorem Readable.flag (h : Readable M S) {g : B → A} {j : B → Token}
    (u : PTS M g) (v : PTS M j) : Check M fun b => (S (g b)).2 (j b) :=
  h.free.pull (u.pair v)

theorem read_norm (s : PTS M fun a => tokens (X a)) (f : LevelCost M F)
    (p : Check M fun z : A × Token => P z.1 z.2) :
    Readable M fun a => norm (X a) (F a) (P a) :=
  ⟨f.compressRank s,(Check.mem (X := fun z : A × Token => X z.1) (pts_up s) PTS.snd).both p⟩

theorem field_lookup {L : A → List ℕ} (s : PTS M fun a => tokens (X a)) (l : PTS M L) :
    LevelCost M fun a => lookup (tokens (X a)) (L a) :=
  pts_lookup (X := fun z : A × Token => X z.1) (pts_up s) (pts_up l) PTS.snd

theorem read_row {L : A → List ℕ} (s : PTS M fun a => tokens (X a)) (l : PTS M L) :
    Readable M fun a => (decodeRow (X a) (L a)).1 := by
  have t := pts_tail l 0
  have r := PTS.map₂ (F := fun _ (x : ℕ) => x / 2) t (PTS.snd.div (PTS.const 2))
  have bit := (field_lookup s t).read (B := A × Token) PTS.fst PTS.snd
  exact read_norm (P := fun a i => lookup (tokens (X a)) (L a).tail i % 2 = 1)
    s (field_lookup s r) (Check.natEq (bit.mod (PTS.const 2)) (PTS.const 1))

def Supported (X : Pins) (s : View Colour) :=
  ∀ i, i ∉ X → s.1 i = 0 ∧ ¬ s.2 i

theorem norm_supported (X : Pins) (f : Token → ℕ) (p : Token → Prop) :
    Supported X (norm X f p) := by
  intro i hi
  exact ⟨by change SignedBags.rank (compress X f) i = 0; rw [SignedBags.rank,dite_eq_right hi],fun m => hi m.1⟩

theorem check_view {T : A → View Colour} (s : PTS M fun a => tokens (X a))
    (u : Readable M S) (v : Readable M T)
    (hu : ∀ a, Supported (X a) (S a)) (hv : ∀ a, Supported (X a) (T a)) :
    Check M fun a => S a = T a := by
  have test : Check M fun z : A × Token =>
      (S z.1).1 z.2 = (T z.1).1 z.2 ∧ ((S z.1).2 z.2 ↔ (T z.1).2 z.2) :=
    (Check.natEq (u.level.read PTS.fst PTS.snd) (v.level.read PTS.fst PTS.snd)).both
      (u.free.iffTest v.free)
  refine (Check.every (P := fun a i =>
    (S a).1 i = (T a).1 i ∧ ((S a).2 i ↔ (T a).2 i)) s test).equiv fun a => ?_
  constructor
  · intro eq
    have all (i : Token) : (S a).1 i = (T a).1 i ∧ ((S a).2 i ↔ (T a).2 i) := by
      by_cases m : i ∈ X a
      · exact eq i m
      obtain ⟨l,p⟩ := hu a i m
      obtain ⟨r,q⟩ := hv a i m
      exact ⟨l.trans r.symm,iff_of_false p q⟩
    exact Prod.ext (funext fun i => (all i).1) (funext fun i => propext (all i).2)
  · intro e i _
    rw [e]
    exact ⟨rfl,Iff.rfl⟩

end HasseJump.Clique.Slots.Syntax.Compiler
