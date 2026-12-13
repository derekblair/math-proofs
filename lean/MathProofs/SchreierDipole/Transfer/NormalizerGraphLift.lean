import MathProofs.SchreierDipole.Transfer.FiberDyadicLaps
import MathProofs.SchreierDipole.Transfer.NormalizingSubgroup

/- Adapted from the PR 155 checkpoint NormalizerGraphLift.lean. -/
namespace SchreierDipole.Transfer
namespace FiberDyadicLaps
universe u v w t
variable {V : Type u} {Q : Type v} {C : Type w} {F : Type t}

theorem iteration_agrees (f : F → F) (n : Nat) (x : F) :
    AffineTwo.iter f n x = iter f n x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

/-- A marked dyadic quotient cycle lifts through a normalizing monodromy
on a finite nonempty fiber on which a 2-subgroup acts transitively.
The actual edge labels, including the closing seam, are preserved. -/
theorem liftFromNormalizer [Finite F]
    (E : C → V → V → Prop) (cs : Nat → C) (proj : V → Q)
    (q : Nat → Q) (emb : F ↪ V) (P : Nat → F → V)
    (returnMap : Equiv.Perm F) (k : Nat)
    (K : Subgroup (Equiv.Perm F)) (hp : IsPGroup 2 K)
    (trans : ∀ x y, ∃ g : K, g.val x = y)
    (normal : returnMap ∈ (Subgroup.normalizer K)) (nx : Nonempty F)
    (hk : 0 < k)
    (sym : ∀ c y z, E c y z → E c z y)
    (proper : ∀ c d y z, E c y z → E d y z → c = d)
    (digon : k = 1 → cs 0 ≠ cs 1)
    (zero : ∀ y, P 0 y = emb y)
    (ret : ∀ y, P (2^k) y = emb (returnMap y))
    (prefixInj : ∀ s, s < 2^k → Function.Injective (P s))
    (qinj : ∀ s t, s < 2^k → t < 2^k → q s = q t → s = t)
    (project : ∀ s, s < 2^k → ∀ y, proj (P s y) = q s)
    (edge : ∀ s, s < 2^k → ∀ y, E (cs s) (P s y) (P (s+1) y)) :
    ∃ l, Cycle E cs (2^(k+l)) (2^k) := by
  obtain ⟨y,l,hret,hprim⟩ :=
    CenterNormalizer.normalized_perm_exact_dyadic K hp trans returnMap normal nx
  refine ⟨l, liftDyadic E cs proj q emb P returnMap y k l hk sym proper digon zero ret
    (fun {a b} h => returnMap.injective h) (fun s hs {a b} h => prefixInj s hs h) ?_ ?_ qinj ?_ ?_⟩
  · simpa only [← iteration_agrees] using hret
  · intro n hn hnl he
    apply hprim n hn hnl
    exact (iteration_agrees _ _ _).trans he
  · intro s t hs _
    exact project s hs _
  · intro s t hs _
    exact edge s hs _

end FiberDyadicLaps
end SchreierDipole.Transfer
