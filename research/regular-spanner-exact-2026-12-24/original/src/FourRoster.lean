import FourUnordered
open Finset Classical
namespace ShapeReduction
variable {V:Type*} [DecidableEq V]
theorem four_pair_roster {a b c d:V} (hab:a≠b) (hac:a≠c) (had:a≠d)
    (hbc:b≠c) (hbd:b≠d) (hcd:c≠d) {B:Finset V}
    (hsub:B⊆{a,b,c,d}) (hcard:B.card=2) :
    B∈({{a,b},{c,d},{a,c},{b,d},{a,d},{b,c}}:Finset (Finset V)) := by
  obtain ⟨u,v,huv,rfl⟩:=card_eq_two.mp hcard
  have hu:u∈({a,b,c,d}:Finset V):=hsub (by simp)
  have hv:v∈({a,b,c,d}:Finset V):=hsub (by simp)
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;>
    first | contradiction | simp [pair_comm]
theorem four_pair_sum (μ:Finset V→ℕ) {a b c d:V} (hab:a≠b) (hac:a≠c) (had:a≠d)
    (hbc:b≠c) (hbd:b≠d) (hcd:c≠d) :
    (∑ B∈({{a,b},{c,d},{a,c},{b,d},{a,d},{b,c}}:Finset (Finset V)),μ B)=
      μ {a,b}+μ {c,d}+μ {a,c}+μ {b,d}+μ {a,d}+μ {b,c} := by
  have hn01:({a,b}:Finset V)≠{c,d}:=by
    intro he
    have hh:a∈({c,d}:Finset V):=by rw [←he]; simp
    simp [hac,had] at hh
  have hn02:({a,b}:Finset V)≠{a,c}:=by
    intro he
    have hh:b∈({a,c}:Finset V):=by rw [←he]; simp
    simp [Ne.symm hab,hbc] at hh
  have hn03:({a,b}:Finset V)≠{b,d}:=by
    intro he
    have hh:a∈({b,d}:Finset V):=by rw [←he]; simp
    simp [hab,had] at hh
  have hn04:({a,b}:Finset V)≠{a,d}:=by
    intro he
    have hh:b∈({a,d}:Finset V):=by rw [←he]; simp
    simp [Ne.symm hab,hbd] at hh
  have hn05:({a,b}:Finset V)≠{b,c}:=by
    intro he
    have hh:a∈({b,c}:Finset V):=by rw [←he]; simp
    simp [hab,hac] at hh
  have hn12:({c,d}:Finset V)≠{a,c}:=by
    intro he
    have hh:d∈({a,c}:Finset V):=by rw [←he]; simp
    simp [Ne.symm had,Ne.symm hcd] at hh
  have hn13:({c,d}:Finset V)≠{b,d}:=by
    intro he
    have hh:c∈({b,d}:Finset V):=by rw [←he]; simp
    simp [Ne.symm hbc,hcd] at hh
  have hn14:({c,d}:Finset V)≠{a,d}:=by
    intro he
    have hh:c∈({a,d}:Finset V):=by rw [←he]; simp
    simp [Ne.symm hac,hcd] at hh
  have hn15:({c,d}:Finset V)≠{b,c}:=by
    intro he
    have hh:d∈({b,c}:Finset V):=by rw [←he]; simp
    simp [Ne.symm hbd,Ne.symm hcd] at hh
  have hn23:({a,c}:Finset V)≠{b,d}:=by
    intro he
    have hh:a∈({b,d}:Finset V):=by rw [←he]; simp
    simp [hab,had] at hh
  have hn24:({a,c}:Finset V)≠{a,d}:=by
    intro he
    have hh:c∈({a,d}:Finset V):=by rw [←he]; simp
    simp [Ne.symm hac,hcd] at hh
  have hn25:({a,c}:Finset V)≠{b,c}:=by
    intro he
    have hh:a∈({b,c}:Finset V):=by rw [←he]; simp
    simp [hab,hac] at hh
  have hn34:({b,d}:Finset V)≠{a,d}:=by
    intro he
    have hh:b∈({a,d}:Finset V):=by rw [←he]; simp
    simp [Ne.symm hab,hbd] at hh
  have hn35:({b,d}:Finset V)≠{b,c}:=by
    intro he
    have hh:d∈({b,c}:Finset V):=by rw [←he]; simp
    simp [Ne.symm hbd,Ne.symm hcd] at hh
  have hn45:({a,d}:Finset V)≠{b,c}:=by
    intro he
    have hh:a∈({b,c}:Finset V):=by rw [←he]; simp
    simp [hab,hac] at hh
  simp [sum_insert, hn01, hn02, hn03, hn04, hn05, hn12, hn13, hn14, hn15, hn23, hn24, hn25, hn34, hn35, hn45,add_assoc]
#print axioms four_pair_roster
#print axioms four_pair_sum
end ShapeReduction
