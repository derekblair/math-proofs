import MathProofs.Erdos151.RamseySixDoubleBudget

/-! With one triple the degree sum on the nine positive vertices
has a second upper bound at equality in the blank ledger. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.EightDoubles
open Frozen TripleWalks

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}
  {U T : Finset Point} {x : Point}

set_option synthInstance.maxSize 2048 in
theorem contact_cost (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 254) (t : (blank L).card = 5) (p : (once L).card = 20)
    (s : (∑ x, (L x).card) = 39) :
    3*links g.graph (supportOf fun v => extra (L v).card) univ + 2*(∑ v, extraCost g.graph L v) ≤
      weighted g.graph (fun v => extra (L v).card) + 127 := by
  have h := of_layer g ok
  have hit := blank_deficit h (by omega)
  have total := gain39 long ok g s
  rw [row_contacts] at total
  have full := full_group_contacts h (covers_blanks ok) (by omega)
  rw [t,p] at full
  have out (y) (j : y ∉ supportOf fun v => extra (L v).card) : (L y).card ≤ 1 := by
    by_contra! big
    exact j (mem_filter.mpr ⟨mem_univ _,show 0 < (L y).card - 1 by omega⟩)
  have outside := outside_gain h out
  rw [LowPairs.extra_support,t,p] at outside
  omega

theorem degrees (h : Rows A L) (sub : T ⊆ U) (size : U.card = 9)
    (three : (L x).card = 3) (single : T = {x}) :
    45 + extraCost A L x + (∑ z ∈ U \ T, ((neighborsIn A univ z).card - 5)) ≤
      links A U univ := by
  have triple : 5 + extraCost A L x ≤ (neighborsIn A univ x).card := by
    have := min_five h.thin x
    unfold extraCost surcharge
    split_ifs <;> omega
  have line (z) (_ : z ∈ U \ T) :
      5 + ((neighborsIn A univ z).card - 5) = (neighborsIn A univ z).card := by
    have := min_five h.thin z
    omega
  have eight : (U \ T).card = 8 := by
    rw [card_sdiff_of_subset sub,size,single,card_singleton]
  have sum := sum_congr rfl line
  rw [sum_add_distrib,sum_const,smul_eq_mul,eight] at sum
  have part := links_add (G := A) (U := univ) (show Disjoint (U \ T) T from sdiff_disjoint)
  have eq : links A T univ = (neighborsIn A univ x).card := by rw [single,links,sum_singleton]
  rw [sdiff_union_of_subset sub,eq] at part
  unfold links at part ⊢
  omega

set_option maxHeartbeats 800000 in
theorem arithmetic {a z i M N F P Q : ℕ} (size : z+a = 8) (degree : a ≤ 5+i)
    (one : i ≤ 1) (total : M = N+2*F) (cap : 2*N ≤ z^2) (side : F ≤ z*(2+i))
    (reserve : 6*M ≤ 120+4*Q) (part : P ≤ Q) (left : F+P ≤ Q+z*i)
    (right : a*a + 2*F + 2*P ≤ a + 2*z + 2*(a*P))
    (need : 38+4*i ≤ 4*a+M) (budget : 8+5*i+3*Q ≤ 4*a+M)
    (tight : 4*a+M ≤ 38+4*i → Q+i ≤ 9) : False := by
  have bound : a ≤ 6 := by omega
  have eq : z = 8-a := by omega
  have alt : 38+4*i < 4*a+M ∨ Q+i ≤ 9 := by
    rcases lt_or_ge (38+4*i) (4*a+M) with lt|le
    · exact .inl lt
    exact .inr (tight le)
  clear tight
  subst z
  interval_cases i <;> interval_cases a <;> norm_num at * <;> omega

end Erdos151.MarkSums.EightDoubles
