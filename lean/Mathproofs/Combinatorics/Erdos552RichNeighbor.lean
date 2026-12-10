import Mathproofs.Combinatorics.Erdos552TightParity

namespace Mathproofs.Erdos552TightPartnerDeletion

open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V]
variable (G : Neighborhoods V)

namespace Neighborhoods

private def richCodegree (u w : V) : ℤ := (G.N u ∩ G.N w).card

private theorem rich_row_exact (q : ℕ) (u w : V)
    (full : (G.N u).card = q+1) :
    G.richCodegree u w =
      1+(if w=u then (q : ℤ) else 0)-(if w ∈ G.zeroRow u then 1 else 0) := by
  classical
  by_cases h : w=u
  · subst w
    have no : u ∉ G.zeroRow u := fun h => ((G.mem_zeroRow u u).mp h).1 rfl
    simp [richCodegree,full,no,add_comm]
  by_cases hz : w ∈ G.zeroRow u
  · have he := Finset.disjoint_iff_inter_eq_empty.mp ((G.mem_zeroRow u w).mp hz).2
    simp [richCodegree,he,h,hz]
  have hex : (G.N u ∩ G.N w).Nonempty := by
    by_contra he
    exact hz ((G.mem_zeroRow u w).mpr ⟨h,Finset.disjoint_left.mpr
      (fun a ha hb => he ⟨a,Finset.mem_inter.mpr ⟨ha,hb⟩⟩)⟩)
  obtain ⟨a,ha⟩ := hex
  have he : G.N u ∩ G.N w = {a} := by
    ext b
    constructor
    · intro hb
      exact Finset.mem_singleton.mpr (G.codegree_one (Ne.symm h)
        (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp hb).2
        (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2)
    · intro hb
      rw [Finset.mem_singleton.mp hb]
      exact ha
  simp [richCodegree,he,h,hz]

private theorem rich_marker_sum (S : Finset V) (u : V) (m : ℤ) :
    (∑ w ∈ S, if w=u then m else 0) = if u ∈ S then m else 0 := by
  classical
  simp

private theorem rich_zero_sum (S B : Finset V) :
    (∑ w ∈ S, if w ∈ B then (1 : ℤ) else 0) = ((S ∩ B).card : ℤ) := by
  classical
  have he : S.filter (fun w => w ∈ B) = S ∩ B := by ext w; simp
  calc
    _ = ∑ _w ∈ S.filter (fun w => w ∈ B), (1 : ℤ) := by rw [Finset.sum_filter]
    _ = _ := by simp [he]

/-- For full u and a tight full v whose partner is x, adjacency u~x
forces exactly one vertex of D(u) in N(v). -/
theorem rich_zero_inter_card (q : ℕ) (u v x : V)
    (du : (G.N u).card = q+1) (dv : (G.N v).card = q+1)
    (tight : G.zeroRow v = {x}) (ux : x ∈ G.N u) :
    (G.N v ∩ G.zeroRow u).card = 1 := by
  classical
  have row : (∑ w ∈ G.N v, G.richCodegree u w) =
      ∑ w ∈ G.N u, G.richCodegree v w := G.three_walk_row_symm u v
  have ur (w : V) := G.rich_row_exact q u w du
  have vr (w : V) := G.rich_row_exact q v w dv
  simp only [ur,vr,tight,Finset.mem_singleton,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,rich_marker_sum,rich_zero_sum,Finset.sum_const,
    nsmul_one,du,dv,ux,if_true] at row
  have sy : u ∈ G.N v ↔ v ∈ G.N u := ⟨G.symm,G.symm⟩
  simp only [sy] at row
  omega

end Neighborhoods

/-- If x is not in D(u), the distinct tight members of its partner fiber
give distinct actual zero-row vertices of u. -/
theorem rich_neighbor_fiber_bound (q : ℕ) (u x : V) (F : Finset V)
    (evenQ : Even q) (du : (G.N u).card = q+1) (ux : x ∈ G.N u)
    (fiber : ∀ v ∈ F, (G.N v).card = q+1 ∧ G.zeroRow v = {x}) :
    x ∈ G.zeroRow u ∨ F.card ≤ (G.zeroRow u).card := by
  classical
  by_cases hx : x ∈ G.zeroRow u
  · exact Or.inl hx
  right
  have wit (v : ↥F) : ∃ y, y ∈ G.N v.val ∧ y ∈ G.zeroRow u := by
    have hv := fiber v.val v.property
    have he := G.rich_zero_inter_card q u v.val x du hv.1 hv.2 ux
    have pos : 0 < (G.N v.val ∩ G.zeroRow u).card := by rw [he]; decide
    obtain ⟨y,hy⟩ := Finset.card_pos.mp pos
    exact ⟨y,Finset.mem_inter.mp hy⟩
  let e (v : ↥F) : ↥(G.zeroRow u) :=
    ⟨Classical.choose (wit v),(Classical.choose_spec (wit v)).2⟩
  have inj : Function.Injective e := by
    intro v w he
    apply Subtype.ext
    by_contra ne
    have hv := fiber v.val v.property
    have hw := fiber w.val w.property
    have vx := G.tight_partner_adj q evenQ v.val x hv.1 hv.2
    have wx := G.tight_partner_adj q evenQ w.val x hw.1 hw.2
    have a : (e v).val ∈ G.N v.val := (Classical.choose_spec (wit v)).1
    have b : (e w).val ∈ G.N w.val := (Classical.choose_spec (wit w)).1
    have same : (e v).val = (e w).val := congrArg Subtype.val he
    have ex := G.codegree_one ne a (same.symm ▸ b) vx wx
    exact hx (ex ▸ (e v).property)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective e inj

#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.rich_zero_inter_card
#print axioms Mathproofs.Erdos552TightPartnerDeletion.rich_neighbor_fiber_bound

end Mathproofs.Erdos552TightPartnerDeletion
