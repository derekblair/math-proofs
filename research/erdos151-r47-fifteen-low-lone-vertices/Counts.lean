import Std
namespace Erdos151R47
def table (d : Int) : Int :=
  if d = 6 then 161 else if d = 7 then 151 else if d = 8 then 139 else if d = 9 then 128 else 117
def phi (d : Int) : Int :=
  if d = 6 then 12 else if d = 7 then 7 else if d = 8 then 2 else 0
theorem table_affine (d : Int) (lo : 6 ≤ d) (hi : d ≤ 10) :
    d*d + table d = 8*d+137+phi d := by
  have h : d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 := by omega
  rcases h with h | h | h | h | h <;> subst d <;> decide
theorem neighbor_affine (d : Int) (lo : 6 ≤ d) (hi : d ≤ 10) :
    217 ≤ 10*d+table d := by
  have h : d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 := by omega
  rcases h with h | h | h | h | h <;> subst d <;> decide
theorem marked_penalty (d₁ d₂ : Int) (lo₁ : 6 ≤ d₁) (lo₂ : 6 ≤ d₂)
    (sum : d₁+d₂ ≤ 14) :
    14+5*(14-(d₁+d₂)) ≤ phi d₁+phi d₂ := by
  have h₁ : d₁=6 ∨ d₁=7 ∨ d₁=8 := by omega
  have h₂ : d₂=6 ∨ d₂=7 ∨ d₂=8 := by omega
  rcases h₁ with h | h | h <;> subst d₁ <;>
    rcases h₂ with h | h | h <;> subst d₂ <;> (first | decide | omega)
theorem sixteen_contradiction (k E H P : Int)
    (hk : 16 ≤ k) (hh : 0 ≤ H) (edges : 2*E ≤ 940 - 6*k-H)
    (penlo : 14*k+5*H ≤ P) (penhi : P ≤ 31*E-12878) : False := by omega
theorem fifteen_edges_423 (E H P : Int)
    (hh : 0 ≤ H) (penlo : 210+5*H ≤ P) (penhi : P ≤ 31*E-12878) : 423 ≤ E := by omega
theorem fifteen_low_neighbor_impossible (E T a : Int)
    (he : 423 ≤ E) (budget : T=850-2*E) (req : 434-E≤a) (leone : a≤6+T) : False := by omega
theorem fifteen_equality (E H B L C : Int)
    (hh : 0 ≤ H) (hs : 423 ≤ E) (capacity : 2*E + H+B ≤ 850)
    (bc : 0 ≤ B) (lc : L≤60) (crossUpper : C ≤ L+B) (crossLower : 64≤C) :
    E=423 ∧ H=0 ∧ B=4 ∧ L=60 ∧ C=64 := by omega
theorem four_low_bound (a b c : Int) (hb : 0≤b) (hc : 0≤c)
    (bound : 12*a + 7*b + 2*c ≤ 40) : a≤3 := by omega
#print axioms table_affine
#print axioms neighbor_affine
#print axioms marked_penalty
#print axioms sixteen_contradiction
#print axioms fifteen_edges_423
#print axioms fifteen_low_neighbor_impossible
#print axioms fifteen_equality
#print axioms four_low_bound
theorem four_distinct_deficits (E t x : Int) (e : E=423) (ht : 2≤t)
    (budget : x ≤ 8+4-t) (req : 434-E≤x) : False := by omega
theorem deficient_cycle_degree (E j x : Int) (e : E=423)
    (budget : x ≤ 10+j) (req : 435-E≤x) : 2≤j := by omega
theorem missing_color_edges (m x : Int) (budget : x ≤ 6) (req : 218-m≤x) : 212≤m := by omega
theorem lower_color_contradiction (e P : Int) (low : e≤211)
    (actual : P = 2230-10*e) (bound : P≤31*e-6439) : False := by omega
#print axioms four_distinct_deficits
#print axioms deficient_cycle_degree
#print axioms missing_color_edges
#print axioms lower_color_contradiction
end Erdos151R47
