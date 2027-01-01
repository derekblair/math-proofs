import MathProofs.HasseJump.ExpressionPool
import MathProofs.HasseJump.ExpressionLength
import MathProofs.HasseJump.ExpressionFuture

/-! # Executable table for a prescribed directed or undirected target

Candidates are constructed once per round. Each key filters the same
pool, checking the resulting graph with that key's future joins. Only
one of the shortest passing expressions survives at each key.
-/

namespace HasseJump.Clique.Search
open Term

variable {V K : Type} [DecidableEq V] [DecidableEq K]

def legal : Term V K → Bool
  | .empty _ | .leaf _ _ => true
  | .paint _ _ t => legal t
  | .link i j t => legal t && decide (i ≠ j)
  | .fork l r => legal l && (legal r && decide (∀ x ∈ l.verts, x ∉ r.verts))

theorem legal_iff (t : Term V K) : legal t = true ↔ t.Valid := by
  induction t <;> simp_all [legal,Valid]

variable (d : Bool) (G : V → V → Prop) [DecidableRel G]

def fitsBit (f : Future K) (t : Term V K) :=
  legal t && decide (∀ x ∈ t.verts, ∀ y ∈ t.verts,
    G x y ↔ t.edgeBit d x y = true ∨ f (t.color x,t.color y) = true)

theorem fitsBit_iff (f : Future K) (t : Term V K) :
    fitsBit d G f t = true ↔ Fits d G f t := by
  simp only [fitsBit,Bool.and_eq_true,decide_eq_true_eq,legal_iff,edgeBit_iff]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.valid,h.arcs⟩⟩

variable [Fintype V]

def test (n : ℕ) (a : Key V K) (t : Term V K) :=
  decide (t.nodes ≤ horizon n) &&
    (decide (∀ x, stamp t x = a.1 x) && fitsBit d G a.2 t)

theorem test_iff (n : ℕ) (a : Key V K) (t : Term V K) :
    test d G n a t = true ↔ t.nodes ≤ horizon n ∧ stamp t = a.1 ∧ Fits d G a.2 t := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,fitsBit_iff]
  exact and_congr Iff.rfl (and_congr ⟨fun h => funext h,fun h => congrFun h⟩ Iff.rfl)

def step (xs : List V) (ks : List K) (b : Bank V K) : Bank V K :=
  let ps := pool xs ks b
  (keys xs ks).filterMap fun a => best (ps.filter (test d G xs.length a))

def bank (xs : List V) (ks : List K) (j : ℕ) : Bank V K :=
  (step d G xs ks)^[j] []

theorem bank_succ (xs : List V) (ks : List K) (j : ℕ) :
    bank d G xs ks (j+1) = step d G xs ks (bank d G xs ks j) := by
  rw [bank,Function.iterate_succ_apply',bank]

theorem bank_length (xs : List V) (ks : List K) (j : ℕ) :
    (bank d G xs ks j).length ≤ capacity xs.length ks.length := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    rw [bank_succ,← keys_length xs ks]
    exact List.length_filterMap_le ..

theorem pool_bound (xs : List V) (ks : List K) (j : ℕ) :
    (pool xs ks (bank d G xs ks j)).length ≤
      trials xs.length ks.length (capacity xs.length ks.length) := by
  have h := bank_length d G xs ks j
  rw [pool_length,trials,trials]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ h))
    (Nat.mul_le_mul_left _ h)) (Nat.mul_le_mul h h)

variable {d G} {xs : List V} {ks : List K} {j : ℕ} {t : Term V K} {f : Future K}

theorem bank_entry (m : t ∈ bank d G xs ks j) :
    t.nodes ≤ horizon xs.length ∧ ∃ g, Fits d G g t := by
  cases j with
  | zero => exact (List.not_mem_nil m).elim
  | succ j =>
    rw [bank_succ,step] at m
    obtain ⟨a,_,e⟩ := List.mem_filterMap.mp m
    have ok := (test_iff d G xs.length a t).mp (List.mem_filter.mp (best_some e).1).2
    exact ⟨ok.1,a.2,ok.2.2⟩

/-- A passing term in the pool can be replaced with a term no longer
than it, preserving only the partial colouring and the completed edges. -/
theorem retain (all : ∀ x, x ∈ xs) (labels : ∀ i, i ∈ ks) (h : Fits d G f t)
    (size : t.nodes ≤ horizon xs.length) (m : t ∈ pool xs ks (bank d G xs ks j)) :
    ∃ u ∈ bank d G xs ks (j+1), Same t u ∧ Fits d G f u ∧ u.nodes ≤ t.nodes := by
  let a : Key V K := (stamp t,f)
  have ok := (test_iff d G xs.length a t).mpr ⟨size,rfl,h⟩
  have hit : t ∈ (pool xs ks (bank d G xs ks j)).filter (test d G xs.length a) :=
    List.mem_filter.mpr ⟨m,ok⟩
  obtain ⟨u,e,le⟩ := best_le hit
  have pass := (test_iff d G xs.length a u).mp (List.mem_filter.mp (best_some e).1).2
  refine ⟨u,?_,stamp_eq.mp pass.2.1,pass.2.2,le⟩
  rw [bank_succ,step]
  exact List.mem_filterMap.mpr ⟨a,mem_keys all labels a,e⟩

end HasseJump.Clique.Search
