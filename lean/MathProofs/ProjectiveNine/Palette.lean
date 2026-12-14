import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Face types and the local tests at a vertex after shrinking the triangular faces.
The colour of a vertex is one if it is unmarked, zero otherwise. -/
namespace ProjectiveNine

def target (k : ℕ) : Prop := k = 4 ∨ k = 8 ∨ k = 16

def avoids (d u : ℕ) : Bool :=
  let skip := fun k => 2*d > u+k || 3*d < 2*u+k
  u ≤ 9 && u ≤ d && skip 4 && skip 8 && skip 16

theorem avoid_iff {d u : ℕ} :
    avoids d u = true ↔ u ≤ 9 ∧ u ≤ d ∧
      ∀ k, target k → 2*d ≤ u+k → 2*u+k ≤ 3*d → False := by
  simp only [avoids, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, target]
  constructor
  · intro h
    refine ⟨h.1.1.1.1,h.1.1.1.2,?_⟩
    rintro k (rfl|rfl|rfl) <;> omega
  · rintro ⟨a,b,h⟩
    have p : ¬ (2*d ≤ u+4 ∧ 2*u+4 ≤ 3*d) := fun t => h 4 (by simp) t.1 t.2
    have q : ¬ (2*d ≤ u+8 ∧ 2*u+8 ≤ 3*d) := fun t => h 8 (by simp) t.1 t.2
    have r : ¬ (2*d ≤ u+16 ∧ 2*u+16 ≤ 3*d) := fun t => h 16 (by simp) t.1 t.2
    omega

/-- Short faces are classified by degree and number of unmarked vertices.
Types 16 and 17 are the two long-face classes. -/
def deg (i : ℕ) : ℕ :=
  if i = 0 then 3 else if i = 1 then 4 else if i < 6 then 5 else
  if i < 9 then 6 else if i < 13 then 7 else if i < 16 then 8 else 9

def bare : ℕ → ℕ
  | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5
  | 6 => 2 | 7 => 3 | 8 => 6 | 9 => 3 | 10 => 4 | 11 => 5
  | 12 => 7 | 13 => 5 | 14 => 6 | 15 => 7 | _ => 0

def fits (i d u : ℕ) : Prop :=
  i < 18 ∧ (i < 16 → d = deg i ∧ u = bare i) ∧
  (16 ≤ i → 9 ≤ d) ∧ (i = 16 → 17 + u ≤ 2*d) ∧ (i = 17 → 6 ≤ u ∧ 2*d < 17+u)

theorem classify {d u : ℕ} (hd : 3 ≤ d) (hn : d = 3 → u ≠ 3)
    (h : avoids d u = true) : ∃ i, fits i d u := by
  by_cases l : 9 ≤ d
  · by_cases g : 17 + u ≤ 2*d
    · exact ⟨16, by simp [fits,l,g]⟩
    · have b : 6 ≤ u := by
        simp only [avoids, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        omega
      exact ⟨17, by simp [fits,l,b,show 2*d < 17+u by omega]⟩
  have f : ∀ a b : Fin 9, 3 ≤ a.val → (a.val = 3 → b.val ≠ 3) →
      avoids a b = true → ∃ i : Fin 16, a.val = deg i ∧ b.val = bare i := by decide
  obtain ⟨i,e,t⟩ := f ⟨d, by omega⟩ ⟨u, by have := (avoid_iff.mp h).2.1; omega⟩ hd hn h
  refine ⟨i, by unfold fits; exact ⟨by omega, fun _ => ⟨e,t⟩, by omega, by omega, by omega⟩⟩

structure Corner where
  x : ℕ
  y : ℕ
  z : ℕ
  c : ℕ
  deriving DecidableEq, Repr

namespace Corner

/-- Values a,b,c are the colours of the neighbors across the three edges
opposite the corresponding incident faces. -/
def around (i v a b : ℕ) : Bool :=
  16 ≤ i || (v+a+b ≤ bare i && bare i+3 ≤ deg i+v+a+b)

def two (i j v a : ℕ) : Bool :=
  16 ≤ i || 16 ≤ j || avoids (deg i+deg j-2) (bare i+bare j-(v+a))

def localTest (q : Corner) (a b c : ℕ) : Bool :=
  around q.x q.c b c && around q.y q.c a c && around q.z q.c a b &&
  two q.y q.z q.c a && two q.x q.z q.c b && two q.x q.y q.c c &&
  (16 ≤ q.z || avoids (deg q.x+deg q.y+deg q.z-6)
    (bare q.x+bare q.y+bare q.z-(3*q.c+a+b+c)))

def viable (q : Corner) : Bool :=
  [0,1].any fun a => [0,1].any fun b => [0,1].any fun c => q.localTest a b c

def Legal (q : Corner) : Prop :=
  q.x ≤ q.y ∧ q.y ≤ q.z ∧ q.z < 18 ∧ q.c ≤ 1 ∧ q.viable = true

def palette : List Corner :=
  (List.range 18).flatMap fun z =>
  (List.range (z+1)).flatMap fun y =>
  (List.range (y+1)).flatMap fun x =>
  [⟨x,y,z,0⟩,⟨x,y,z,1⟩].filter viable

theorem mem_palette {q : Corner} (h : q.Legal) : q ∈ palette := by
  obtain ⟨x,y,z,c⟩ := q
  rcases h with ⟨a,b,d,e,v⟩
  change c ≤ 1 at e
  simp only [palette, List.mem_flatMap, List.mem_range, List.mem_filter]
  refine ⟨z,d,y,Nat.lt_succ_of_le b,x,Nat.lt_succ_of_le a,?_,v⟩
  rcases show c = 0 ∨ c = 1 by omega with rfl|rfl <;> simp

end Corner

end ProjectiveNine
