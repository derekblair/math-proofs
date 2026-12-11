import Lean

namespace BalancedNine.FibreAggregate

-- n0 counts physical singleton fibres (four active channels).
-- n1,n2,n3,n4 count other fibres by their number of active channels.
structure Counts where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat

def quotient (c : Counts) : Nat := c.n0+c.n1+c.n2+c.n3+c.n4
def extra (c : Counts) : Nat := 3*c.n1+c.n2+2*c.n3+3*c.n4
def omitted (c : Counts) : Nat := 3*c.n1+2*c.n2+c.n3
def active (c : Counts) : Nat := 4*c.n0+c.n1+2*c.n2+3*c.n3+4*c.n4

theorem conservation (c : Counts) : active c + omitted c = 4*quotient c := by
  unfold active omitted quotient
  omega

theorem exact_charge (c : Counts) :
    omitted c + 3*(c.n1+c.n3+2*c.n4) = 2*extra c := by
  unfold omitted extra
  omega

-- The two unconstrained multiplicities n3 and n4 determine
-- the other three, once the totals are given.
theorem recover (c : Counts) (q e s d : Nat)
    (hq : quotient c=q) (he : extra c=e) (hs : omitted c=s)
    (hd : 3*d+s=2*e) :
    c.n1+c.n3+2*c.n4=d ∧
    c.n2+e=s+c.n3+3*c.n4 ∧
    c.n0+d+s+c.n3+2*c.n4=q+e := by
  unfold quotient at hq
  unfold extra at he
  unfold omitted at hs
  omega

-- Conversely every solution of these three linear equations
-- has the stated quotient count, extra cardinality and omissions.
theorem totals_of_recovery (c : Counts) (q e s d : Nat)
    (hd : 3*d+s=2*e)
    (h1 : c.n1+c.n3+2*c.n4=d)
    (h2 : c.n2+e=s+c.n3+3*c.n4)
    (h0 : c.n0+d+s+c.n3+2*c.n4=q+e) :
    quotient c=q ∧ extra c=e ∧ omitted c=s := by
  unfold quotient extra omitted
  omega

theorem rank_seven_weight_congruence (c : Counts)
    (h : quotient c+extra c=21) :
    (active c) % 3 = 0 := by
  have hc := conservation c
  have he := exact_charge c
  omega

#print axioms conservation
#print axioms exact_charge
#print axioms recover
#print axioms totals_of_recovery
#print axioms rank_seven_weight_congruence

end BalancedNine.FibreAggregate
