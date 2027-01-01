import MathProofs.DyadicRank.Hierarchy

/-! Balanced moments from the supplied strips, including nonminimal widths.
No rank tests are made on the weighted kernels. -/
noncomputable section
namespace DyadicRank.Hier
open Finset
variable {V K : Type}

abbrev Rect (V K : Type) := List (Strip V K)

abbrev Index (a : Rect V K) := (i : Fin a.length) → Fin (a.get i).length

theorem index_le (a : Rect V K) (R : ℕ) (h : ∀ p ∈ a, p.length ≤ R) :
    Fintype.card (Index a) ≤ R ^ a.length := by
  unfold Index
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∏ _i : Fin a.length, R := prod_le_prod (fun i _ => h _ (List.get_mem _ i))
    _ = _ := by simp

variable [CommRing K]

def first (a : Rect V K) (x : V) (j : Index a) := ∏ i, ((a.get i).get (j i)).1 x
def second (a : Rect V K) (y : V) (j : Index a) := ∏ i, ((a.get i).get (j i)).2 y

def point (a : Rect V K) (x y : V) := (a.map fun t => entry t x y).prod

private theorem entry_sum (a : Strip V K) (x y : V) :
    entry a x y = ∑ i : Fin a.length, (a.get i).1 x * (a.get i).2 y := by
  rw [← Fin.sum_ofFn]
  simpa only [entry, List.ofFn_get, Function.comp_def] using
    congrArg List.sum (List.map_ofFn (f := a.get) (g := fun t => t.1 x * t.2 y))

theorem point_eq (a : Rect V K) (x y : V) :
    point a x y = ∑ j : Index a, first a x j * second a y j := by
  calc
    _ = ∏ i, entry (a.get i) x y := by
      rw [← Fin.prod_ofFn]
      simpa only [point, List.ofFn_get, Function.comp_def] using
        congrArg List.prod (List.map_ofFn (f := a.get) (g := fun t => entry t x y))
    _ = _ := by
      simp_rw [entry_sum]
      rw [Fintype.prod_sum]
      simp only [first, second, prod_mul_distrib]

def pair (a b : Rect V K) (s t : Finset V) (u v : V → K) :=
  ∑ i, ∑ j, moment s u (first a) (first b) i j * moment t v (second a) (second b) i j

theorem pair_eq (a b : Rect V K) (s t : Finset V) (u v : V → K) :
    pair a b s t u v = ∑ x ∈ s, ∑ y ∈ t, u x * v y * point (a ++ b) x y := by
  rw [pair, contract]
  simp_rw [← point_eq]
  simp [point]

/-- For small blocks reconstruct the entries. Otherwise group the first
floor(p/2) paths against the remainder. R is any proposed width. -/
def rectangle (R : ℕ) (a : Rect V K) (s t : Finset V) (u v : V → K) :=
  let k := a.length / 2
  if s.card + t.card ≤ 1 then 0 else if s.card + t.card < R^k then
    ∑ x ∈ s, ∑ y ∈ t, u x * v y * point a x y
  else pair (a.take k) (a.drop k) s t u v

theorem rectangle_eq (R : ℕ) (a : Rect V K) (s t : Finset V) (u v : V → K) :
    rectangle R a s t u v = ∑ x ∈ s, ∑ y ∈ t, u x * v y * point a x y := by
  by_cases h : s.card + t.card ≤ 1
  · have he : s.card = 0 ∨ t.card = 0 := by omega
    rcases he with e|e <;> rw [card_eq_zero.mp e] <;> simp [rectangle, pair_eq]
  · simp [rectangle, pair_eq, h]

omit [CommRing K] in
theorem dimensions (R : ℕ) (a : Rect V K) (h : ∀ p ∈ a, p.length ≤ R) (k : ℕ) (hk : k ≤ a.length) :
    Fintype.card (Index (a.take k)) ≤ R^k ∧
    Fintype.card (Index (a.drop k)) ≤ R^(a.length-k) := by
  constructor
  · simpa [List.length_take, hk] using index_le (a.take k) R (fun p hp => h p (List.mem_of_mem_take hp))
  · simpa using index_le (a.drop k) R (fun p hp => h p (List.mem_of_mem_drop hp))

end DyadicRank.Hier
