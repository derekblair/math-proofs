import Mathproofs.Combinatorics.Erdos552TightPartnerDeletion

/-! Derivation of the local zero-row identity and tight-row commutator. -/
namespace Mathproofs.Erdos552TightPartnerDeletion

open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V]
variable (G : Neighborhoods V)

private theorem common_nonempty {x y : V}
    (h : ¬Disjoint (G.N x) (G.N y)) : (G.N x ∩ G.N y).Nonempty := by
  by_contra e
  exact h (Finset.disjoint_left.mpr (fun v hx hy => e ⟨v,Finset.mem_inter.mpr ⟨hx,hy⟩⟩))

namespace Neighborhoods

/-- Every nonzero off-diagonal codegree in one row is counted exactly
once by an actual two-edge path, since there are no C4s. -/
theorem row_path_count (x : V) :
    (((Finset.univ : Finset V).erase x) \ G.zeroRow x).card =
      ∑ v ∈ G.N x, ((G.N v).erase x).card := by
  classical
  let paths (v : V) := (G.N v).erase x
  have dis :
      ((G.N x : Finset V) : Set V).PairwiseDisjoint paths := by
    intro u hu v hv ne
    refine Finset.disjoint_left.mpr ?_
    intro w hw hw'
    have same := G.codegree_one ne (G.symm hu) (G.symm hv)
      (Finset.mem_of_mem_erase hw) (Finset.mem_of_mem_erase hw')
    exact (Finset.ne_of_mem_erase hw) same.symm
  have eq :
      (((Finset.univ : Finset V).erase x) \ G.zeroRow x) =
        (G.N x).biUnion paths := by
    ext y
    constructor
    · intro hy
      obtain ⟨n, d⟩ := Finset.mem_sdiff.mp hy
      have ndis := common_nonempty G
        (fun h => d ((G.mem_zeroRow x y).mpr ⟨Finset.ne_of_mem_erase n,h⟩))
      obtain ⟨v,hv⟩ := ndis
      obtain ⟨hvx,hvy⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_biUnion.mpr ⟨v,hvx,
        Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase n,G.symm hvy⟩⟩
    · intro hy
      obtain ⟨v,hv,hpv⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨hne,hn⟩ := Finset.mem_erase.mp hpv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩,?_⟩
      intro hd
      exact Finset.disjoint_left.mp ((G.mem_zeroRow x y).mp hd).2 hv (G.symm hn)
  rw [eq,Finset.card_biUnion dis]

/-- At order q²+q−1 the exact row identity valid in the no-surplus
regime follows from finite C4-free path counting. -/
theorem zero_row_identity (z : V → ℕ) (q : ℕ) (x : V)
    (order : Fintype.card V+1=q*q+q)
    (degs : ∀ v, (G.N v).card+z v=q+1) :
    (G.zeroRow x).card+2 = z x*q+(∑ v ∈ G.N x, z v) := by
  classical
  have sum : (∑ v ∈ G.N x, ((G.N v).erase x).card) + (∑ v ∈ G.N x, z v) =
      (G.N x).card*q := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _v ∈ G.N x, q := by
        apply Finset.sum_congr rfl
        intro v hv
        have h := degs v
        have er := Finset.card_erase_add_one (G.symm hv)
        omega
      _ = _ := by simp [Nat.nsmul_eq_mul]
  have zeroSub : G.zeroRow x ⊆ (Finset.univ : Finset V).erase x := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨((G.mem_zeroRow x v).mp hv).1,Finset.mem_univ _⟩
  have count := Finset.card_sdiff_add_card_eq_card zeroSub
  rw [G.row_path_count x] at count
  have er : ((Finset.univ : Finset V).erase x).card+1=Fintype.card V := by
    simpa only [Finset.card_univ] using
      (Finset.card_erase_add_one (Finset.mem_univ x))
  have degProd := congrArg (fun n : ℕ => n*q) (degs x)
  simp only [Nat.add_mul,Nat.one_mul] at degProd
  omega

/-- The unit specialization used by weighted deletion. -/
theorem zero_row_unit_identity (z : V → ℕ) (q : ℕ) (x : V)
    (order : Fintype.card V+1=q*q+q)
    (degs : ∀ v, (G.N v).card+z v=q+1) (unitDeficit : z x=1) :
    (G.zeroRow x).card+2 = q+(∑ v ∈ G.N x, z v) := by
  simpa only [unitDeficit,Nat.one_mul] using G.zero_row_identity z q x order degs

/-- The arithmetic tightness charge of three identifies a unique actual
off-diagonal zero partner, rather than assuming a chosen function. -/
theorem exists_tight_partner (z : V → ℕ) (q : ℕ) (v : V)
    (order : Fintype.card V+1=q*q+q)
    (degs : ∀ w, (G.N w).card+z w=q+1) (full : z v=0)
    (charge : (∑ w ∈ G.N v, z w)=3) :
    ∃ p, G.zeroRow v={p} := by
  have h := G.zero_row_identity z q v order degs
  rw [full,charge,Nat.zero_mul,Nat.zero_add] at h
  exact Finset.card_eq_one.mp (by omega)

private def ind (S : Finset V) (v : V) : ℤ := if v ∈ S then 1 else 0

private def cc (u v : V) : ℤ := (G.N u ∩ G.N v).card

private theorem cc_as_sum (u v : V) : G.cc u v = ∑ w ∈ G.N u, ind (G.N v) w := by
  classical
  have eq : (G.N u).filter (fun w => w ∈ G.N v) = G.N u ∩ G.N v := by
    ext w
    simp
  calc
    G.cc u v = ∑ _w ∈ (G.N u).filter (fun w => w ∈ G.N v), (1 : ℤ) := by
      simp [cc,eq]
    _ = _ := by simp only [Finset.sum_filter,ind]

/-- Commutativity here is literal reversal of the middle adjacency in a
sum over the ends of every three-edge walk. -/
theorem three_walk_row_symm (u v : V) :
    (∑ w ∈ G.N v, G.cc u w) = ∑ w ∈ G.N u, G.cc v w := by
  classical
  simp only [G.cc_as_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have symm : a ∈ G.N b ↔ b ∈ G.N a := ⟨G.symm,G.symm⟩
  simp only [ind,symm]

private theorem tight_row_exact (q : ℕ) (u p w : V)
    (full : (G.N u).card=q+1) (unique : G.zeroRow u={p}) :
    G.cc u w = 1+(if w=u then (q : ℤ) else 0)-(if w=p then 1 else 0) := by
  classical
  have hp : p ∈ G.zeroRow u := by rw [unique]; simp
  obtain ⟨pn,dis⟩ := (G.mem_zeroRow u p).mp hp
  by_cases hu : w=u
  · subst w
    have q' : ((G.N u).card : ℤ) = (q : ℤ)+1 := by exact_mod_cast full
    simp only [cc,Finset.inter_self,if_true,if_neg pn.symm,sub_zero]
    omega
  by_cases hw : w=p
  · subst w
    have em : G.N u ∩ G.N p = ∅ := Finset.disjoint_iff_inter_eq_empty.mp dis
    simp [cc,em,pn]
  have ndis : ¬Disjoint (G.N u) (G.N w) := by
    intro h
    have hz : w ∈ G.zeroRow u := (G.mem_zeroRow u w).mpr ⟨hu,h⟩
    rw [unique,Finset.mem_singleton] at hz
    exact hw hz
  obtain ⟨a,ha⟩ := common_nonempty G ndis
  have one : G.N u ∩ G.N w = {a} := by
    ext b
    constructor
    · intro hb
      exact Finset.mem_singleton.mpr (G.codegree_one (Ne.symm hu)
        (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp hb).2
        (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2)
    · intro hb
      rw [Finset.mem_singleton.mp hb]
      exact ha
  simp [cc,one,hu,hw]

private theorem sum_single_marker (S : Finset V) (u : V) (m : ℤ) :
    (∑ w ∈ S, (if w=u then m else 0)) = if u∈S then m else 0 := by
  classical
  simp

/-- Tight full rows commute at their exact partner indices; this is a
derived theorem, with no matrix or external recognition assumption. -/
theorem tight_row_commutator (q : ℕ) (u v pu pv : V)
    (du : (G.N u).card=q+1) (dv : (G.N v).card=q+1)
    (zu : G.zeroRow u={pu}) (zv : G.zeroRow v={pv}) :
    pu ∈ G.N v ↔ pv ∈ G.N u := by
  classical
  have row := G.three_walk_row_symm u v
  have uRow (w : V) := G.tight_row_exact q u pu w du zu
  have vRow (w : V) := G.tight_row_exact q v pv w dv zv
  simp only [uRow,vRow,Finset.sum_add_distrib,Finset.sum_sub_distrib,sum_single_marker]
    at row
  have edge : u ∈ G.N v ↔ v ∈ G.N u := ⟨G.symm,G.symm⟩
  simp only [edge] at row
  have cards : (G.N u).card = (G.N v).card := du.trans dv.symm
  simp only [Finset.sum_const, nsmul_one, cards] at row
  by_cases h₁ : pu ∈ G.N v <;> by_cases h₂ : pv ∈ G.N u <;>
    simp [h₁,h₂] at row ⊢ <;> omega

end Neighborhoods

#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.row_path_count
#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.zero_row_identity
#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.zero_row_unit_identity
#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.exists_tight_partner
#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.three_walk_row_symm
#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.tight_row_commutator

end Mathproofs.Erdos552TightPartnerDeletion
