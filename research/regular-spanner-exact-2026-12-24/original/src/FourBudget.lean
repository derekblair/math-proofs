import WindowSharpActual
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
theorem complement_pair_capacity {k a b u v:ℕ} (hk:5≤k) (hab:a+b=2*(k-4)) (ha:k-4≤a)
    (hu:0<u→k+u≤a+5) (hv:0<v→k+v≤b+5) :
    u+v≤max 2 (1+(a-(k-4))) := by
  by_cases h0:u=0
  · by_cases h1:v=0
    · simp [h0,h1]
    · have hh:=hv (by omega)
      omega
  · by_cases h1:v=0
    · have hh:=hu (by omega)
      omega
    · have hhu:=hu (by omega)
      have hhv:=hv (by omega)
      omega
theorem four_positive_card_budget_ordered {k a b c d u v w x y z:ℕ}
    (hk:5≤k) (_ha:1≤a) (hb:1≤b) (_hc:1≤c) (hd:1≤d)
    (hab:a+b=k-4) (hcd:c+d=k-4) (haa:b≤a) (hcc:d≤c) (hac:c≤a)
    (hu:0<u→k+u≤a+b+5) (hv:0<v→k+v≤c+d+5)
    (hw:0<w→k+w≤a+c+5) (hx:0<x→k+x≤b+d+5)
    (hy:0<y→k+y≤a+d+5) (hz:0<z→k+z≤b+c+5) :
    u+v+w+x+y+z≤max 6 (k-1) := by
  have h1:u+v≤2:=by
    have hU:u≤1:=by by_cases h:u=0; omega; have hh:=hu (by omega); omega
    have hV:v≤1:=by by_cases h:v=0; omega; have hh:=hv (by omega); omega
    omega
  have h2:=complement_pair_capacity (a:=a+c) (b:=b+d) hk (by omega) (by omega) hw hx
  have h3:=complement_pair_capacity (a:=a+d) (b:=b+c) hk (by omega) (by omega) hy hz
  have hδ:(a+c-(k-4))+(a+d-(k-4))≤k-6:=by omega
  clear hu hv hw hx hy hz
  omega
#print axioms four_positive_card_budget_ordered
end ShapeReduction
