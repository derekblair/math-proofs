import MathProofs.SchreierDipole.Transfer.CenterNormalizer
import MathProofs.SchreierDipole.Transfer.AffineTwoGroup

/- Adapted from the PR 155 checkpoint CentralReturn.lean. -/
namespace SchreierDipole.Transfer
namespace CenterNormalizer
open scoped IsMulCommutative
set_option maxHeartbeats 800000
variable {G X : Type*} [Group G]

def centerAut (T : G ≃* G) : Subgroup.center G ≃* Subgroup.center G where
  toFun z := ⟨T z, mem_center_equiv T z z.property⟩
  invFun z := ⟨T.symm z, mem_center_equiv T.symm z z.property⟩
  left_inv z := Subtype.ext (T.symm_apply_apply z)
  right_inv z := Subtype.ext (T.apply_symm_apply z)
  map_mul' a b := Subtype.ext (map_mul T (a : G) (b : G))

/-- A permutation normalizing the action and preserving the chosen center
orbit acts affinely in that orbit. -/
theorem central_fixed_orbit [Finite G] (hp : IsPGroup 2 G)
    (S : G →* Equiv.Perm X) (x : X)
    (F : Equiv.Perm X) (T : G ≃* G)
    (norm : ∀ g x, F (S g x) = S (T g) (F x))
    (same : q S x = q S (F x)) :
    ∃ y j, AffineTwo.iter F (2^j) y = y := by
  obtain ⟨a, ha⟩ := (Quotient.exact same : (orbital S).r x (F x))
  let L : Additive (Subgroup.center G) ≃+ Additive (Subgroup.center G) :=
    (centerAut T).toAdditive
  let ev : Additive (Subgroup.center G) → X := fun z => S ((Additive.toMul z : Subgroup.center G)) x
  have int : ∀ z, F (ev z) = ev (L z + Additive.ofMul a) := by
    intro z
    change F (S ((Additive.toMul z : Subgroup.center G)) x) = S (T ((Additive.toMul z : Subgroup.center G)) * a) x
    rw [norm, ← ha, map_mul]
    rfl
  have H : IsPGroup 2 (Multiplicative (Additive (Subgroup.center G))) :=
    hp.to_subgroup _
  obtain ⟨z,j,hz,_⟩ := AffineTwoGroup.concrete_exact_dyadic H L (Additive.ofMul a)
  have hit : ∀ n z, AffineTwo.iter F n (ev z) =
      ev (AffineTwo.iter (fun z => L z + Additive.ofMul a) n z) := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      have h := ih z
      change F (AffineTwo.iter F n (ev z)) = ev (L (AffineTwo.iter (fun z => L z + Additive.ofMul a) n z) + Additive.ofMul a)
      exact (congrArg F h).trans (int _)
  exact ⟨ev z,j,(hit _ z).trans (congrArg ev hz)⟩

def autPow (T : G ≃* G) : Nat → G ≃* G
  | 0 => MulEquiv.refl G
  | n+1 => (autPow T n).trans T

theorem perm_pow_iter (F : Equiv.Perm X) (n : Nat) (x : X) :
    (F^n) x = AffineTwo.iter F n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; rfl

theorem norm_pow (S : G →* Equiv.Perm X) (F : Equiv.Perm X) (T : G ≃* G)
    (norm : ∀ g x, F (S g x) = S (T g) (F x)) (n : Nat) (g : G) (x : X) :
    (F^n) (S g x) = S (autPow T n g) ((F^n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, norm]
    rfl

theorem descend_iter (S : G →* Equiv.Perm X) (F : Equiv.Perm X) (T : G ≃* G)
    (norm : ∀ g x, F (S g x) = S (T g) (F x)) (n : Nat) (x : X) :
    AffineTwo.iter (descend S F T norm) n (q S x) =
      q S (AffineTwo.iter F n x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [AffineTwo.iter, AffineTwo.iter, ih, descend_mk]

/-- Any dyadic return in the center-orbit quotient yields a dyadic return
upstairs, via the commutative group structure on the preserved center orbit. -/
theorem lift_center_return [Finite G] (hp : IsPGroup 2 G)
    (S : G →* Equiv.Perm X)
    (F : Equiv.Perm X) (T : G ≃* G)
    (norm : ∀ g x, F (S g x) = S (T g) (F x))
    (z : Q S) (k : Nat)
    (ret : AffineTwo.iter (descend S F T norm) (2^k) z = z) :
    ∃ y j, AffineTwo.iter F (2^j) y = y := by
  induction z using Quotient.inductionOn with
  | h x =>
    change AffineTwo.iter (descend S F T norm) (2^k) (q S x) = q S x at ret
    rw [descend_iter] at ret
    have same : q S x = q S ((F^(2^k : Nat)) x) := by
      rw [perm_pow_iter, ret]
    obtain ⟨y,j,h⟩ := central_fixed_orbit hp S x (F^(2^k : Nat))
      (autPow T (2^k)) (norm_pow S F T norm _) same
    refine ⟨y,j+k,?_⟩
    have e : ⇑(F^(2^k : Nat)) = fun x => AffineTwo.iter F (2^k) x := by
      funext x
      exact perm_pow_iter F _ x
    rw [e, AffineTwo.iter_block] at h
    rw [Nat.pow_add]
    exact h

end CenterNormalizer
end SchreierDipole.Transfer
