import MathProofs.SchreierDipole.Transfer.SchreierFiber
import MathProofs.SchreierDipole.Transfer.TwoShoreAction

/- Adapted from the PR 155 checkpoint ActualRightCosetLift.lean. -/
namespace SchreierDipole.Transfer
namespace MetabelianSchreier
open FiberDyadicLaps TwoShoreAction

variable {G C : Type*} [Group G]

theorem right_right (H : Subgroup G) (a b : G) (x : RC H) :
    right H b (right H a x) = right H (a*b) x := by
  refine Quotient.inductionOn x ?_
  intro u
  change mk H ((u*a)*b) = mk H (u*(a*b))
  rw [mul_assoc]

theorem right_one (H : Subgroup G) (x : RC H) : right H 1 x = x := by
  refine Quotient.inductionOn x ?_
  intro u
  change mk H (u*1) = mk H u
  rw [mul_one]

def rightPerm (H : Subgroup G) (g : G) : Equiv.Perm (RC H) where
  toFun := right H g
  invFun := right H g⁻¹
  left_inv x := by rw [right_right, mul_inv_cancel, right_one]
  right_inv x := by rw [right_right, inv_mul_cancel, right_one]

def permRep (H : Subgroup G) : G →* Equiv.Perm (RC H) where
  toFun g := rightPerm H g⁻¹
  map_one' := by ext x; change right H (1:G)⁻¹ x = x; simp [right_one]
  map_mul' g h := by
    ext x
    change right H (g*h)⁻¹ x = right H g⁻¹ (right H h⁻¹ x)
    rw [right_right, mul_inv_rev]

theorem right_projection (H N : Subgroup G) (g : G) (x : RC H) :
    proj H (H⊔N) le_sup_left (right H g x) =
      right (H⊔N) g (proj H (H⊔N) le_sup_left x) := by
  refine Quotient.inductionOn x ?_
  intro u
  rfl

theorem right_fiber_fixed (H N : Subgroup G) [N.Normal]
    (n : N) (x : RC H) :
    proj H (H⊔N) le_sup_left (right H (n:G) x) =
      proj H (H⊔N) le_sup_left x := by
  refine Quotient.inductionOn x ?_
  intro u
  change mk (H⊔N) (u*(n:G)) = mk (H⊔N) u
  apply (mk_eq (H⊔N) _ _).2
  apply (show N ≤ H⊔N from le_sup_right)
  have he : u * (u*(n:G))⁻¹ = u * (n:G)⁻¹ * u⁻¹ := by group
  rw [he]
  exact (inferInstance : N.Normal).conj_mem _ (N.inv_mem n.property) u

theorem mapped_normalizes (H N : Subgroup G) [N.Normal]
    (g : G) : permRep H g ∈ Subgroup.normalizer (N.map (permRep H)) := by
  let A := permRep H
  have forward : ∀ g p, p ∈ N.map A →
      A g * p * (A g)⁻¹ ∈ N.map A := by
    intro g p hp
    obtain ⟨n,hn,rfl⟩ := hp
    refine ⟨g*n*g⁻¹,(inferInstance : N.Normal).conj_mem _ hn g,?_⟩
    simp only [map_mul,map_inv]
  apply Subgroup.mem_normalizer_iff.mpr
  intro p
  change p ∈ N.map A ↔ A g * p * (A g)⁻¹ ∈ N.map A
  constructor
  · exact forward g p
  · intro h
    have hh := forward g⁻¹ _ h
    rw [map_inv] at hh
    simpa [mul_assoc] using hh

abbrev CosetEdge (H : Subgroup G) (marks : C → G) (c : C) (x y : RC H ⊕ RC H) :=
  matchPerm (rightPerm H (marks c)) x = y

/-- A marked bipartite right-coset graph: a dyadic tape closing on the
normal-2-subgroup quotient lifts to an actual labelled simple dyadic cycle. -/
theorem right_coset_dyadic_lift (H N : Subgroup G) [N.Normal] [Finite (RC H)]
    (hp : IsPGroup 2 N) (marks : C → G) (cs : Nat → C) (r : G) (k : Nat)
    (hk : 0 < k)
    (proper : ∀ a b (x : RC H), right H (marks a) x = right H (marks b) x → a=b)
    (digon : k = 1 → cs 0 ≠ cs 1)
    (last : markedPrefix (fun c => matchPerm (rightPerm (H⊔N) (marks c))) cs (2^k)
      (Sum.inl (mk (H⊔N) r)) = Sum.inl (mk (H⊔N) r))
    (qinj : ∀ s t, s < 2^k → t < 2^k →
      markedPrefix (fun c => matchPerm (rightPerm (H⊔N) (marks c))) cs s (Sum.inl (mk (H⊔N) r)) =
      markedPrefix (fun c => matchPerm (rightPerm (H⊔N) (marks c))) cs t (Sum.inl (mk (H⊔N) r)) → s=t) :
    ∃ l, Cycle (CosetEdge H marks) cs (2^(k+l)) (2^k) := by
  let A := permRep H
  let K := N.map A
  apply two_shore_quotient_lift (CosetEdge H marks) cs (proj H (H⊔N) le_sup_left)
    (fun c => rightPerm H (marks c)) (fun c => rightPerm (H⊔N) (marks c))
    (mk H r) k K (hp.map A) _ _ _ _ _ hk _ _ digon last qinj
  · intro c
    simpa only [K, A, permRep, MonoidHom.coe_mk, OneHom.coe_mk, inv_inv] using
      mapped_normalizes H N (marks c)⁻¹
  · rintro ⟨g, ⟨n, hn, rfl⟩⟩ x
    exact right_fiber_fixed H N (⟨n⁻¹, N.inv_mem hn⟩ : N) x
  · intro y z hy hz
    obtain ⟨n, hn⟩ := normal_fiber_transitive H N r y z hy hz
    refine ⟨⟨A ((n:G)⁻¹), ⟨(n:G)⁻¹, N.inv_mem n.property, rfl⟩⟩, ?_⟩
    change right H ((n:G)⁻¹)⁻¹ y = z
    rw [inv_inv]
    exact hn
  · intro c y; exact right_projection H N (marks c) y
  · intro c x; rfl
  · intro c x y he
    change matchPerm (rightPerm H (marks c)) y = x
    rw [← he]
    exact (matchPerm (rightPerm H (marks c))).left_inv x
  · intro c d x y hc hd
    have h := hc.trans hd.symm
    cases x with
    | inl x => exact proper _ _ _ (Sum.inr.inj h)
    | inr x =>
      have hEq : right H (marks c)⁻¹ x = right H (marks d)⁻¹ x := Sum.inl.inj h
      apply proper c d (right H (marks c)⁻¹ x)
      conv => rhs; rw [hEq]
      rw [right_right, right_right, inv_mul_cancel, inv_mul_cancel]

end MetabelianSchreier
end SchreierDipole.Transfer
