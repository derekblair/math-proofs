import FourBudget
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
theorem four_positive_card_budget {k a b c d u v w x y z:ℕ}
    (hk:5≤k) (ha:1≤a) (hb:1≤b) (hc:1≤c) (hd:1≤d)
    (hab:a+b=k-4) (hcd:c+d=k-4)
    (hu:0<u→k+u≤a+b+5) (hv:0<v→k+v≤c+d+5)
    (hw:0<w→k+w≤a+c+5) (hx:0<x→k+x≤b+d+5)
    (hy:0<y→k+y≤a+d+5) (hz:0<z→k+z≤b+c+5) :
    u+v+w+x+y+z≤max 6 (k-1) := by
  by_cases h1:b≤a <;> by_cases h2:d≤c
  · by_cases h3:c≤a
    · have hh:=four_positive_card_budget_ordered (a:=a) (b:=b) (c:=c) (d:=d) (u:=u) (v:=v) (w:=w) (x:=x) (y:=y) (z:=z) hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intro h; have hh:=hu h; omega) (by intro h; have hh:=hv h; omega) (by intro h; have hh:=hw h; omega) (by intro h; have hh:=hx h; omega) (by intro h; have hh:=hy h; omega) (by intro h; have hh:=hz h; omega)
      omega
    · have hh:=four_positive_card_budget_ordered (a:=c) (b:=d) (c:=a) (d:=b) (u:=v) (v:=u) (w:=w) (x:=x) (y:=z) (z:=y) hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intro h; have hh:=hv h; omega) (by intro h; have hh:=hu h; omega) (by intro h; have hh:=hw h; omega) (by intro h; have hh:=hx h; omega) (by intro h; have hh:=hz h; omega) (by intro h; have hh:=hy h; omega)
      omega
  · by_cases h3:d≤a
    · have hh:=four_positive_card_budget_ordered (a:=a) (b:=b) (c:=d) (d:=c) (u:=u) (v:=v) (w:=y) (x:=z) (y:=w) (z:=x) hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intro h; have hh:=hu h; omega) (by intro h; have hh:=hv h; omega) (by intro h; have hh:=hy h; omega) (by intro h; have hh:=hz h; omega) (by intro h; have hh:=hw h; omega) (by intro h; have hh:=hx h; omega)
      omega
    · have hh:=four_positive_card_budget_ordered (a:=d) (b:=c) (c:=a) (d:=b) (u:=v) (v:=u) (w:=y) (x:=z) (y:=x) (z:=w) hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intro h; have hh:=hv h; omega) (by intro h; have hh:=hu h; omega) (by intro h; have hh:=hy h; omega) (by intro h; have hh:=hz h; omega) (by intro h; have hh:=hx h; omega) (by intro h; have hh:=hw h; omega)
      omega
  · by_cases h3:c≤b
    · have hh:=four_positive_card_budget_ordered (a:=b) (b:=a) (c:=c) (d:=d) (u:=u) (v:=v) (w:=z) (x:=y) (y:=x) (z:=w) hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intro h; have hh:=hu h; omega) (by intro h; have hh:=hv h; omega) (by intro h; have hh:=hz h; omega) (by intro h; have hh:=hy h; omega) (by intro h; have hh:=hx h; omega) (by intro h; have hh:=hw h; omega)
      omega
    · have hh:=four_positive_card_budget_ordered (a:=c) (b:=d) (c:=b) (d:=a) (u:=v) (v:=u) (w:=z) (x:=y) (y:=w) (z:=x) hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intro h; have hh:=hv h; omega) (by intro h; have hh:=hu h; omega) (by intro h; have hh:=hz h; omega) (by intro h; have hh:=hy h; omega) (by intro h; have hh:=hw h; omega) (by intro h; have hh:=hx h; omega)
      omega
  · by_cases h3:d≤b
    · have hh:=four_positive_card_budget_ordered (a:=b) (b:=a) (c:=d) (d:=c) (u:=u) (v:=v) (w:=x) (x:=w) (y:=z) (z:=y) hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intro h; have hh:=hu h; omega) (by intro h; have hh:=hv h; omega) (by intro h; have hh:=hx h; omega) (by intro h; have hh:=hw h; omega) (by intro h; have hh:=hz h; omega) (by intro h; have hh:=hy h; omega)
      omega
    · have hh:=four_positive_card_budget_ordered (a:=d) (b:=c) (c:=b) (d:=a) (u:=v) (v:=u) (w:=x) (x:=w) (y:=y) (z:=z) hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by intro h; have hh:=hv h; omega) (by intro h; have hh:=hu h; omega) (by intro h; have hh:=hx h; omega) (by intro h; have hh:=hw h; omega) (by intro h; have hh:=hy h; omega) (by intro h; have hh:=hz h; omega)
      omega

#print axioms four_positive_card_budget
end ShapeReduction
