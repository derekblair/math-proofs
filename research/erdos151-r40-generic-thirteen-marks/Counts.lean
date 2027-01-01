import Std
namespace Erdos151R40
def tab (d : Int) : Int :=
  if d=4 then 140 else if d=5 then 129 else if d=6 then 118 else
  if d=7 then 104 else if d=8 then 95 else 86
def phi (d : Int) : Int :=
  if d=4 then 29 else if d=5 then 19 else if d=6 then 11 else if d=7 then 2 else 0
theorem table_affine (d : Int) (lo : 4≤d) (hi : d≤9) :
    d*d+tab d=8*d+95+phi d := by
  have h : d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 := by omega
  rcases h with h|h|h|h|h|h <;> subst d <;> decide
theorem mark_penalty (d e : Int) (hd : 4≤d) (he : 4≤e)
    (d9 : d≤9) (e9 : e≤9) (s : d+e≤13) :
    13+8*(13-d-e)≤phi d+phi e := by
  have h : d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 := by omega
  have h' : e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 ∨ e=9 := by omega
  rcases h with h|h|h|h|h|h <;> subst d <;>
    rcases h' with h|h|h|h|h|h <;> subst e <;> (first | decide | omega)
theorem thirteen_four_deficit (E H P : Int) (hd : 4≤H)
    (s : 2*E≤655-H) (L : 169+8*H≤P) (U : P≤24*E-7600) : False := by omega
theorem actual_wing_counts (j k t : Nat) (center : 4≤j) (hk : k≤2+t) :
    4≤j-2+(4+t-k) := by omega
#print axioms table_affine
#print axioms mark_penalty
#print axioms thirteen_four_deficit
#print axioms actual_wing_counts
theorem exact_combined_range (E H : Int) (hn : 0≤H)
    (L : 169+8*H≤24*E-7600) (U : 2*E≤655-H) :
    324≤E ∧ E≤327 ∧ H≤3 ∧ (E=324 → H=0) := by omega
theorem upper_endpoint_incidence (B C : Int) (b : B≤1) (h : 54≤C)
    (r : C≤52+B) : False := by omega
theorem vertex_official_range (E m : Int) (he : 325≤E) (hh : E≤326)
    (hm : m≤147) (hl : E≤180+m) :
    (E=325 ∧ (m=145 ∨ m=146 ∨ m=147)) ∨ (E=326 ∧ (m=146 ∨ m=147)) := by omega
theorem final_adjacent_count : (145 : Nat) + 22/3 + 4 + 3 <161 := by decide
#print axioms exact_combined_range
#print axioms upper_endpoint_incidence
#print axioms vertex_official_range
#print axioms final_adjacent_count
end Erdos151R40
