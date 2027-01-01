import MathProofs.HasseJump.CountJobCost

/-! # Sharing a separator program across binary prefixes

A mask gives two allowed bits per question. Missing entries allow either
answer. Local masks enforce the tie decisions on routed arcs. A separate
root mask excludes a true decision at any noncover.
-/

namespace HasseJump.CountProgram.Guarded
open Sheets
open Binary (Word)
open HasseTreedepth Param

abbrev Mask := List (Bool × Bool)

def allows (bits : Word) (m : Mask) : Bool :=
  (List.range bits.length).all fun j =>
    let a := m.getD j (true,true)
    bif bits.getD j false then a.2 else a.1

theorem allows_empty (bits : Word) : allows bits [] = true := by
  unfold allows
  rw [List.all_eq_true]
  intro i _
  have ok (b : Bool) : (bif b then true else true) = true := by cases b <;> rfl
  simp only [getD_of_ge (l := ([] : Mask)) (true,true) (Nat.zero_le i),ok]

private theorem allows_cons (b : Bool) (bits : Word) (a : Bool × Bool) (m : Mask) :
    allows (b :: bits) (a :: m) = ((bif b then a.2 else a.1) && allows bits m) := by
  unfold allows
  rw [List.length_cons,all_range_succ]
  simp only [List.getD_cons_zero,List.getD_cons_succ]

variable {α : Type}

def mask (keys : List α) (test : α → Bool → Bool) : Mask :=
  keys.map fun x => (test x false,test x true)

theorem allows_mask (keys : List α) (test : α → Bool → Bool) (bits : Word) :
    allows bits (mask keys test) = true ↔
      ∀ q ∈ (keys.zip bits).reverse, test q.1 q.2 = true := by
  simp only [List.mem_reverse]
  induction keys generalizing bits with
  | nil => simp [mask,allows_empty]
  | cons x xs ih =>
    cases bits with
    | nil => simp [allows]
    | cons b bs =>
      change allows (b :: bs) ((test x false,test x true) :: mask xs test) = true ↔ _
      rw [allows_cons,Bool.and_eq_true,ih,List.zip_cons_cons,List.forall_mem_cons]
      cases b <;> rfl

variable {V : Type} (keys : List (V × V)) (E : Arcs V)

def localMask (f : V → ℕ) := mask keys fun e b =>
  decide (E e.1 e.2 = true → tied E f e.1 e.2 = b)

def rootMask := mask keys fun e b =>
  decide (E e.1 e.2 = false → false = b)

theorem allows_root (bits : Word) :
    allows bits (rootMask keys E) = true ↔ outside E (keys.zip bits).reverse := by
  simp only [rootMask,allows_mask,decide_eq_true_eq,outside]

theorem allows_local (bits : Word) (f : V → ℕ) :
    Legal (fixes (keys.zip bits).reverse) E f ↔
      Legal (fun _ _ => True) E f ∧ allows bits (localMask keys E f) = true := by
  simp only [localMask,allows_mask,decide_eq_true_eq,legal_iff]
  constructor
  · rintro ⟨real,check⟩
    exact ⟨⟨real,fun _ _ _ => trivial⟩,fun q h e => check _ _ e q h rfl⟩
  · rintro ⟨⟨real,_⟩,check⟩
    refine ⟨real,?_⟩
    intro x y e q h eq
    have a := check q h
    rw [eq] at a
    exact a e

theorem pts_allows {M : CostModel} : PTS M fun q : Word × Mask => allows q.1 q.2 := by
  have entry : PTS M fun q : (Word × Mask) × ℕ => q.1.2.getD q.2 (true,true) :=
    PTS.getD' PTS.fst.snd' PTS.snd (true,true)
  have bit : PTS M fun q : (Word × Mask) × ℕ => q.1.1.getD q.2 false :=
    PTS.getD' PTS.fst.fst' PTS.snd false
  exact pts_allB (PTS.range' (PTS.length' PTS.fst)) (PTS.cond' bit entry.snd' entry.fst')

end HasseJump.CountProgram.Guarded
