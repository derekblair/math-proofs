import Mathlib

namespace MajorityCuts

def distance (x y : ℕ) : ℕ :=
  ((List.range 5).filter fun i => x.testBit i && !y.testBit i).length

def compatible (x y : ℕ) : Bool :=
  decide (2 ≤ max (distance x y) (distance y x))

/-- Ascending cliques of the directed representation of the symmetric graph. -/
def cliques : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _+1, [] => [[]]
  | k+1, x::xs => cliques k xs ++ (cliques k (xs.filter (compatible x))).map (x::·)

theorem clique_enum (k : ℕ) {xs ys : List ℕ} (hk : xs.length ≤ k)
    (h : ys.Sublist xs)
    (hp : ys.Pairwise (fun a b => compatible a b = true)) :
    ys ∈ cliques k xs := by
  induction k generalizing xs ys with
  | zero =>
    have hx : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    have hy : ys=[] := List.sublist_nil.mp h
    subst ys
    simp [cliques]
  | succ k ih =>
    cases h with
    | slnil => simp [cliques]
    | @cons ys xs a h =>
      rw [cliques]
      apply List.mem_append_left
      exact ih (by simpa using hk) h hp
    | @cons_cons ys xs a h =>
      rw [cliques]
      apply List.mem_append_right
      apply List.mem_map.mpr
      rw [List.pairwise_cons] at hp
      have hf : ys.Sublist (xs.filter (compatible a)) := by
        have hy : ys.filter (compatible a) = ys := List.filter_eq_self.mpr hp.1
        simpa only [hy] using h.filter (compatible a)
      have hlen : (xs.filter (compatible a)).length ≤ k :=
        (List.length_filter_le _ _).trans (by simpa using hk)
      exact ⟨ys,ih hlen hf hp.2,rfl⟩

def supports (n : ℕ) (empty : Bool) : List ℕ :=
  if empty then List.range (2^n) else (List.range (2^n)).drop 1

def bound : ℕ → Bool → ℕ
 | 0,false => 0
 | 0,true => 1
 | 1,_ => 1
 | 2,false => 1
 | 2,true => 2
 | 3,_ => 2
 | 4,false => 3
 | 4,true => 4
 | 5,_ => 6
 | _,_ => 32

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem checked (n : Fin 6) (zero : Bool) :
  ((cliques (supports n zero).length (supports n zero)).all fun l => decide (l.length ≤ bound n zero)) = true := by
  fin_cases n <;> cases zero <;> decide +kernel

theorem clique_bound (n : Fin 6) (zero : Bool) (ys : List ℕ)
    (h : ys.Sublist (supports n zero))
    (hp : ys.Pairwise (fun a b => compatible a b = true)) :
    ys.length ≤ bound n zero := by
  exact of_decide_eq_true ((List.all_eq_true.mp (checked n zero)) ys (clique_enum _ le_rfl h hp))

def oneSide (q : ℕ) : ℕ :=
  ((List.range q).map (fun i => bound (4-i) true)).sum + bound (5-q) false

theorem cut_table (q : Fin 6) : oneSide q + oneSide (5-q) ≤ 17 := by
  fin_cases q <;> decide

theorem smaller_eight (q : Fin 6) (l u : ℕ)
    (hl : l ≤ oneSide q) (hu : u ≤ oneSide (5-q)) :
    l+u ≤ 17 ∧ min l u ≤ 8 := by
  have h := cut_table q
  omega

#print axioms clique_enum
#print axioms clique_bound
#print axioms smaller_eight
end MajorityCuts
