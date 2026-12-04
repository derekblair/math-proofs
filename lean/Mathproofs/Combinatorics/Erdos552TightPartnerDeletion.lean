import Mathlib.Tactic

/-! Finite adjacency and weighted deletion core for the exact two-point C4 argument. -/
namespace Mathproofs.Erdos552TightPartnerDeletion

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- Finite symmetric, loopless neighborhoods with the C4-free codegree bound.
No polarity-plane hypothesis is included. -/
structure Neighborhoods (V : Type*) [DecidableEq V] where
  N : V → Finset V
  self : ∀ v, v ∉ N v
  symm : ∀ {v w}, w ∈ N v → v ∈ N w
  codegree_one : ∀ {v w a b}, v ≠ w →
    a ∈ N v → a ∈ N w → b ∈ N v → b ∈ N w → a = b

variable (G : Neighborhoods V)

namespace Neighborhoods

/-- This is the exact local consequence of the tight-row commutator, once
its adjacency matching law has been proved. The partner image lies in the
low layer, and is the only neighbor there among other partner images. -/
theorem tight_image_unique_neighbor (Z W : Finset V) (f : V → V)
    (full : Z ⊆ W) (low : ∀ v ∈ Z, f v ∉ W)
    (partner_edge : ∀ v ∈ Z, f v ∈ G.N v)
    (commute : ∀ u ∈ Z, ∀ v ∈ Z, f u ∈ G.N v → f v ∈ G.N u)
    (v) (hv : v ∈ Z) (x) (hx : x ∈ Z.image f) (h : x ∈ G.N v) :
    x = f v := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  by_contra hfx
  have hn : u ≠ v := fun e => hfx (congrArg f e)
  have hu' := partner_edge u hu
  have hv' := partner_edge v hv
  have hs := commute u hu v hv h
  exact hn (G.codegree_one hfx (G.symm hu') (G.symm hs) (G.symm h) (G.symm hv'))

/-- Zero-common-neighbor partners, excluding the diagonal. -/
noncomputable def zeroRow [Fintype V] (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y => y ≠ x ∧ Disjoint (G.N x) (G.N y))

theorem mem_zeroRow [Fintype V] (x y : V) :
    y ∈ G.zeroRow x ↔ y ≠ x ∧ Disjoint (G.N x) (G.N y) := by
  classical
  simp [zeroRow]

/-- The actual full vertices lost when one point is deleted: its full
neighbors, together with the point itself if full. -/
def lostAt (W : Finset V) (v : V) : Finset V :=
  (G.N v ∩ W) ∪ (if v ∈ W then {v} else ∅)

def survivors (W S : Finset V) : Finset V :=
  W \ S.biUnion (G.lostAt W)

theorem survives_iff (W S : Finset V) (v : V) :
    v ∈ G.survivors W S ↔ v ∈ W ∧ v ∉ S ∧ Disjoint (G.N v) S := by
  classical
  constructor
  · intro hv
    obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hv
    refine ⟨hw,?_,Finset.disjoint_left.mpr ?_⟩
    · intro hs
      apply hn (Finset.mem_biUnion.mpr ⟨v,hs,?_⟩)
      exact Finset.mem_union.mpr (Or.inr (by simp [hw]))
    · intro u hnu hu
      exact hn (Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_union.mpr
        (Or.inl (Finset.mem_inter.mpr ⟨G.symm hnu,hw⟩))⟩)
  · rintro ⟨hw,hs,hd⟩
    refine Finset.mem_sdiff.mpr ⟨hw,?_⟩
    intro hl
    obtain ⟨u,hu,he⟩ := Finset.mem_biUnion.mp hl
    rcases Finset.mem_union.mp he with h | h
    · exact Finset.disjoint_left.mp hd (G.symm (Finset.mem_inter.mp h).1) hu
    · by_cases hwu : u ∈ W
      · have h' : v = u := by simpa [hwu] using h
        exact hs (h'.symm ▸ hu)
      · simp [hwu] at h

private theorem card_biUnion_bound {K U : Type*} [DecidableEq K] [DecidableEq U]
    (S : Finset K) (P : K → Finset U) :
    (S.biUnion P).card ≤ ∑ v ∈ S, (P v).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hn ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hn]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Exact local cost to the full layer, written without truncated
subtraction. r is the number of low neighbors, z the degree deficit. -/
theorem lostAt_weight (W : Finset V) (z : V → ℕ) (q : ℕ)
    (degs : ∀ v, (G.N v).card + z v = q+1) (v : V) :
    ((G.lostAt W v).card : ℤ) +
      (((G.N v \ W).card : ℤ)-1+z v-(if v ∈ W then 1 else 0)) = q := by
  classical
  have part := Finset.card_sdiff_add_card_inter (G.N v) W
  have e := degs v
  by_cases hv : v ∈ W
  · have dis : Disjoint (G.N v ∩ W) ({v} : Finset V) := by
      refine Finset.disjoint_left.mpr ?_
      intro u hu hs
      have h : u = v := Finset.mem_singleton.mp hs
      exact G.self v (h ▸ (Finset.mem_inter.mp hu).1)
    have eq : (G.lostAt W v).card = (G.N v ∩ W).card + 1 := by
      simp only [lostAt,hv,if_true,Finset.card_union_of_disjoint dis,Finset.card_singleton]
    simp only [eq,hv,if_true]
    omega
  · have eq : (G.lostAt W v).card = (G.N v ∩ W).card := by simp [lostAt,hv]
    simp only [eq,hv,if_false]
    omega

/-- Weighted deletion of the non-tight neighbors of a single active unit
vertex. Its entire bound is on actual preserved full vertices. The displayed
row identity is a local double-count assumption in this version; no recognition
or plane-extension premise is assumed or used. -/
theorem weighted_delete [Fintype V] (W Z : Finset V) (f : V → V)
    (z : V → ℕ) (q : ℕ) (x : V)
    (full : Z ⊆ W) (low : ∀ v ∈ Z, f v ∉ W)
    (zFull : ∀ v ∈ W, z v = 0)
    (degs : ∀ v, (G.N v).card+z v = q+1)
    (unitDeficit : z x = 1)
    (active : x ∈ Z.image f)
    (partner_edge : ∀ v ∈ Z, f v ∈ G.N v)
    (partner_zero : ∀ v ∈ Z, Disjoint (G.N v) (G.N (f v)))
    (commute : ∀ u ∈ Z, ∀ v ∈ Z, f u ∈ G.N v → f v ∈ G.N u)
    (row : (G.zeroRow x).card+2 = q+(∑ v ∈ G.N x, z v)) :
    let S := G.N x \ Z
    ((G.survivors W S).card : ℤ) + (S.card : ℤ)*q ≥
      (W.card : ℤ) + (Z.image f).card + 1 - 2*S.card := by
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
  have dMass : D.card+2=q+a := row.trans (congrArg (fun y => q+y) aEq)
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
  have weightLower : (X.card : ℤ)+1-2*e ≤ ∑ v ∈ S, b v := by
    have lowerCount : (X.card : ℤ)+1-e ≤ (Seen.card : ℤ)+a := by omega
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
    (W.card : ℤ)+(X.card : ℤ)+1-2*e
  omega

end Neighborhoods

#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.tight_image_unique_neighbor
#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.survives_iff
#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.lostAt_weight
#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.weighted_delete

end Mathproofs.Erdos552TightPartnerDeletion
