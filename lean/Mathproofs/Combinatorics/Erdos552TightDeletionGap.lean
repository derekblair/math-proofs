import Mathproofs.Combinatorics.Erdos552TightParity

/-! Fixed-deficit generic row and weighted deletion at order q²+q+1−g. -/
namespace Mathproofs.Erdos552TightPartnerDeletion

open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V]
variable (G : Neighborhoods V)

namespace Neighborhoods

/-- At order q²+q+1−g the exact row identity valid in the no-surplus
regime follows from finite C4-free path counting. -/
theorem zero_row_identity_gap (z : V → ℕ) (q g : ℕ) (x : V)
    (order : Fintype.card V+g=q*q+q+1)
    (degs : ∀ v, (G.N v).card+z v=q+1) :
    (G.zeroRow x).card+g = z x*q+(∑ v ∈ G.N x, z v) := by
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
theorem zero_row_unit_identity_gap (z : V → ℕ) (q g : ℕ) (x : V)
    (order : Fintype.card V+g=q*q+q+1)
    (degs : ∀ v, (G.N v).card+z v=q+1) (unitDeficit : z x=1) :
    (G.zeroRow x).card+g = q+(∑ v ∈ G.N x, z v) := by
  simpa only [unitDeficit,Nat.one_mul] using G.zero_row_identity_gap z q g x order degs

/-- The arithmetic tightness charge of g+1 identifies a unique actual
off-diagonal zero partner, rather than assuming a chosen function. -/
theorem exists_tight_partner_gap (z : V → ℕ) (q g : ℕ) (v : V)
    (order : Fintype.card V+g=q*q+q+1)
    (degs : ∀ w, (G.N w).card+z w=q+1) (full : z v=0)
    (charge : (∑ w ∈ G.N v, z w)=g+1) :
    ∃ p, G.zeroRow v={p} := by
  have h := G.zero_row_identity_gap z q g v order degs
  rw [full,charge,Nat.zero_mul,Nat.zero_add] at h
  exact Finset.card_eq_one.mp (by omega)

private theorem card_biUnion_bound {K U : Type*} [DecidableEq K] [DecidableEq U]
    (S : Finset K) (P : K → Finset U) :
    (S.biUnion P).card ≤ ∑ v ∈ S, (P v).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hn ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hn]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Weighted deletion of the non-tight neighbors of a single active unit
vertex. Its entire bound is on actual preserved full vertices. The displayed
row identity is a local double-count assumption in this version; no recognition
or plane-extension premise is assumed or used. -/
theorem weighted_delete_gap (W Z : Finset V) (f : V → V)
    (z : V → ℕ) (q g : ℕ) (x : V)
    (full : Z ⊆ W) (low : ∀ v ∈ Z, f v ∉ W)
    (zFull : ∀ v ∈ W, z v = 0)
    (degs : ∀ v, (G.N v).card+z v = q+1)
    (unitDeficit : z x = 1)
    (active : x ∈ Z.image f)
    (partner_edge : ∀ v ∈ Z, f v ∈ G.N v)
    (partner_zero : ∀ v ∈ Z, Disjoint (G.N v) (G.N (f v)))
    (commute : ∀ u ∈ Z, ∀ v ∈ Z, f u ∈ G.N v → f v ∈ G.N u)
    (row : (G.zeroRow x).card+g = q+(∑ v ∈ G.N x, z v)) :
    let S := G.N x \ Z
    ((G.survivors W S).card : ℤ) + (S.card : ℤ)*q ≥
      (W.card : ℤ) + (Z.image f).card + (g : ℤ) - 1 - 2*S.card := by
  classical
  let X := Z.image f
  let S := G.N x \ Z
  let K := G.N x ∩ Z
  let D := G.zeroRow x
  let Miss := X.erase x ∩ D
  let Seen := X.erase x \ D
  let e := S.card
  let a := ∑ v ∈ S, z v
  let r (v : V) := (G.N v \ W).card
  have apart : Disjoint X W := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hw
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact low u hu hw
  have finish (v : V) (hv : v ∈ Z) (y : V) (hy : y ∈ X) (hn : y ∈ G.N v) :
      y = f v :=
    G.tight_image_unique_neighbor Z W f full low partner_edge commute v hv y hy hn
  have kD : K ⊆ D := by
    intro v hv
    obtain ⟨hv,hz⟩ := Finset.mem_inter.mp hv
    have fx := finish v hz x active (G.symm hv)
    apply (G.mem_zeroRow x v).mpr
    exact ⟨(fun h => G.self x (h ▸ hv)),by
      rw [fx]
      exact (partner_zero v hz).symm⟩
  have dk : Disjoint K Miss := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hm
    exact Finset.disjoint_left.mp apart
      (Finset.mem_of_mem_erase (Finset.mem_inter.mp hm).1)
      (full (Finset.mem_inter.mp hv).2)
  have missBound : K.card + Miss.card ≤ D.card := by
    rw [← Finset.card_union_of_disjoint dk]
    exact Finset.card_le_card (Finset.union_subset kD
      (fun _ h => (Finset.mem_inter.mp h).2))
  have degreeX : (G.N x).card = q := by
    have h := degs x
    rw [unitDeficit] at h
    omega
  have kMass : e+K.card=q := by
    simpa [S,K,e,degreeX] using Finset.card_sdiff_add_card_inter (G.N x) Z
  have seenMass : Seen.card+Miss.card+1 = X.card := by
    have h := Finset.card_sdiff_add_card_inter (X.erase x) D
    have he := Finset.card_erase_add_one active
    change Seen.card+Miss.card = (X.erase x).card at h
    have he' : (X.erase x).card + 1 = X.card := he
    omega
  have aEq : (∑ v ∈ G.N x, z v) = a := by
    symm
    apply Finset.sum_subset (Finset.sdiff_subset)
    intro v hv hs
    have hz : v ∈ Z := by
      by_contra h
      exact hs (Finset.mem_sdiff.mpr ⟨hv,h⟩)
    exact zFull _ (full hz)
  have dMass : D.card+g=q+a := row.trans (congrArg (fun y => q+y) aEq)
  have covered : Seen ⊆ S.biUnion (fun v => (G.N v ∩ X).erase x) := by
    intro y hy
    obtain ⟨hm,hD⟩ := Finset.mem_sdiff.mp hy
    have yX := Finset.mem_of_mem_erase hm
    have yNe := Finset.ne_of_mem_erase hm
    have ndis : ¬ Disjoint (G.N x) (G.N y) :=
      fun h => hD ((G.mem_zeroRow x y).mpr ⟨yNe,h⟩)
    have hh : (G.N x ∩ G.N y).Nonempty := by
      by_contra h
      exact ndis (Finset.disjoint_left.mpr (fun v hx hy =>
        h ⟨v,Finset.mem_inter.mpr ⟨hx,hy⟩⟩))
    obtain ⟨v,hv⟩ := hh
    obtain ⟨hvx,hvy⟩ := Finset.mem_inter.mp hv
    have nz : v ∉ Z := by
      intro vz
      exact yNe ((finish v vz y yX (G.symm hvy)).trans
        (finish v vz x active (G.symm hvx)).symm)
    exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_sdiff.mpr ⟨hvx,nz⟩,
      Finset.mem_erase.mpr ⟨yNe,Finset.mem_inter.mpr ⟨G.symm hvy,yX⟩⟩⟩
  have perCover (v : V) (hv : v ∈ S) :
      ((G.N v ∩ X).erase x).card+1 ≤ r v := by
    have vx : v ∈ G.N x := (Finset.mem_sdiff.mp hv).1
    have mx : x ∈ G.N v ∩ X := Finset.mem_inter.mpr ⟨G.symm vx,active⟩
    rw [Finset.card_erase_add_one mx]
    apply Finset.card_le_card
    intro y hy
    rcases Finset.mem_inter.mp hy with ⟨hN,hX⟩
    exact Finset.mem_sdiff.mpr ⟨hN,fun hW => Finset.disjoint_left.mp apart hX hW⟩
  have cBound : Seen.card+e ≤ ∑ v ∈ S, r v := by
    have h₁ := Finset.card_le_card covered
    have h₂ := card_biUnion_bound S (fun v => (G.N v ∩ X).erase x)
    have h₃ : (∑ v ∈ S, (((G.N v ∩ X).erase x).card+1)) ≤ ∑ v ∈ S, r v :=
      Finset.sum_le_sum (fun v hv => perCover v hv)
    rw [Finset.sum_add_distrib] at h₃
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at h₃
    change (∑ v ∈ S, ((G.N v ∩ X).erase x).card)+e ≤ _ at h₃
    omega
  let b (v : V) : ℤ := (r v : ℤ)-1+z v-(if v ∈ W then 1 else 0)
  have indicatorBound :
      (∑ v ∈ S, (if v ∈ W then (1 : ℤ) else 0)) ≤ (e : ℤ) := by
    calc
      _ ≤ ∑ _v ∈ S, (1 : ℤ) := Finset.sum_le_sum (fun v _ => by split <;> norm_num)
      _ = _ := by simp [e]
  have weightLower : (X.card : ℤ)+(g : ℤ)-1-2*e ≤ ∑ v ∈ S, b v := by
    have lowerCount : (X.card : ℤ)+(g : ℤ)-1-e ≤ (Seen.card : ℤ)+a := by omega
    have rr : (Seen.card : ℤ)+e ≤ ((∑ v ∈ S, r v : ℕ) : ℤ) := by exact_mod_cast cBound
    have bz : (∑ v ∈ S, (z v : ℤ)) = (a : ℤ) := by simp [a]
    have br : (∑ v ∈ S, (r v : ℤ)) = ((∑ v ∈ S, r v : ℕ) : ℤ) := by simp
    have ones : (∑ _v ∈ S, (1 : ℤ)) = (e : ℤ) := by simp [e]
    simp only [b,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    rw [bz,br,ones]
    omega
  let Lost := S.biUnion (G.lostAt W)
  have unionBound : (Lost.card : ℤ) ≤ ∑ v ∈ S, ((G.lostAt W v).card : ℤ) := by
    exact_mod_cast card_biUnion_bound S (G.lostAt W)
  have total : (∑ v ∈ S, ((G.lostAt W v).card : ℤ)) + (∑ v ∈ S,b v) =
      (e : ℤ)*q := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _v ∈ S, (q : ℤ) :=
        Finset.sum_congr rfl (fun v _ => G.lostAt_weight W z q degs v)
      _ = _ := by simp [e]
  have subsetLost : Lost ⊆ W := by
    intro v hv
    obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp hv
    rcases Finset.mem_union.mp hu with h | h
    · exact (Finset.mem_inter.mp h).2
    · by_cases hw : u ∈ W
      · have he : v = u := by simpa [hw] using h
        exact he.symm ▸ hw
      · simp [hw] at h
  have surv := Finset.card_sdiff_add_card_eq_card subsetLost
  change (((W \ Lost).card : ℕ) : ℤ) + (e : ℤ)*q ≥
    (W.card : ℤ)+(X.card : ℤ)+(g : ℤ)-1-2*e
  omega

end Neighborhoods

/-- No local commutation, partner adjacency, or row count assumed. The
remaining premises describe degrees and identify actual tight rows. -/
theorem weighted_delete_of_tight_rows_gap (W Z : Finset V) (f : V → V)
    (z : V → ℕ) (q g : ℕ) (x : V)
    (evenQ : Even q) (order : Fintype.card V+g=q*q+q+1)
    (full : Z ⊆ W) (low : ∀ v ∈ Z, f v ∉ W)
    (zFull : ∀ v ∈ W, z v=0)
    (degs : ∀ v, (G.N v).card+z v=q+1)
    (unitDeficit : z x=1)
    (active : x ∈ Z.image f)
    (tight : ∀ v ∈ Z, G.zeroRow v={f v}) :
    let S := G.N x \ Z
    ((G.survivors W S).card : ℤ)+(S.card : ℤ)*q ≥
      (W.card : ℤ)+(Z.image f).card+(g : ℤ)-1-2*S.card := by
  have d (v : V) (hv : v ∈ Z) : (G.N v).card=q+1 := by
    simpa only [zFull v (full hv),Nat.add_zero] using degs v
  have adj (v : V) (hv : v ∈ Z) : f v ∈ G.N v :=
    G.tight_partner_adj q evenQ v (f v) (d v hv) (tight v hv)
  have zero (v : V) (hv : v ∈ Z) : Disjoint (G.N v) (G.N (f v)) := by
    have h : f v ∈ G.zeroRow v := by rw [tight v hv]; simp
    exact ((G.mem_zeroRow v (f v)).mp h).2
  have comm (u : V) (hu : u ∈ Z) (v : V) (hv : v ∈ Z) :
      f u ∈ G.N v → f v ∈ G.N u :=
    (G.tight_row_commutator q u v (f u) (f v) (d u hu) (d v hv)
      (tight u hu) (tight v hv)).mp
  exact G.weighted_delete_gap W Z f z q g x full low zFull degs unitDeficit active
    adj zero comm (G.zero_row_unit_identity_gap z q g x order degs unitDeficit)

#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.zero_row_identity_gap
#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.zero_row_unit_identity_gap
#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.exists_tight_partner_gap
#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.weighted_delete_gap
#print axioms Mathproofs.Erdos552TightPartnerDeletion.weighted_delete_of_tight_rows_gap

end Mathproofs.Erdos552TightPartnerDeletion
