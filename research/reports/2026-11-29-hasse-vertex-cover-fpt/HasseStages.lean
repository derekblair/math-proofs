import HasseBatch

/-! Negative offsets cannot increase the positive part of a
population. The array width is controlled by the two dimensions,
so the bound stays linear in the population through all levels. -/
namespace HasseCounting
open CoMoMActualLoop CoMoMActualStep CoMoMRecursiveEvaluator
open VertexCoverMoments CoMoMSquareSystem CoMoMRecursiveGeneric

def width (R M : ℕ) := M * 2^(R+M)

def tree (R M r : ℕ) := (width R M+2)^r

def Within {J : Type} (p : J →₀ ℤ) (n : ℕ) := ∀ j, (p j).toNat ≤ n

theorem within_child {J : Type} [Fintype J] [DecidableEq J]
    {p : Coord J →₀ ℤ} {n : ℕ} (hp : Within p n) (a : J → ℕ) :
    Within (inactiveTarget (fun i => p (Sum.inl i)) a) n := by
  intro i
  have g := hp (Sum.inl i)
  rw [inactiveTarget_apply]
  omega

theorem charge_bound {U : Type} [Fintype U] {W r n a v : ℕ}
    (size : Fintype.card U ≤ W) (hv : v ≤ n) (f : U → ℕ)
    (one : a ≤ (W+2)^r*(n+1)) (all : ∀ u, f u ≤ (W+2)^r*(n+1)) :
    a+(∑ u, f u)+(v+1) ≤ (W+2)^(r+1)*(n+1) := by
  let p := (W+2)^r*(n+1)
  have h : n+1 ≤ p := Nat.le_mul_of_pos_left _ (by positivity)
  have t : (∑ u, f u) ≤ W*p := by
    calc
      _ ≤ ∑ _u : U, p := Finset.sum_le_sum fun u _ => all u
      _ = Fintype.card U*p := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ size
  change a ≤ p at one
  rw [pow_succ',Nat.mul_assoc]
  change _ ≤ (W+2)*p
  rw [Nat.add_mul]
  omega

variable {K : Type} [Fintype K] [DecidableEq K]

theorem batch_bound {R M n : ℕ} (hM : Fintype.card K ≤ M)
    (r : ℕ) (hr : r ≤ R) (D : K → Alphabet r → ℚ) (m : K → ℕ)
    (p : Alphabet r →₀ ℤ) (hp : Within p n) :
    (batch r D m p).stages ≤ tree R M r*(n+1) := by
  induction r generalizing m with
  | zero => simp [batch,tree]
  | succ r ih =>
    have hw : Fintype.card (Unknown (Alphabet r) K) ≤ width R M := by
      rw [Fintype.card_prod,offsetLE_card,cardAlphabet]
      exact Nat.mul_le_mul hM ((Nat.choose_le_two_pow ..).trans
        (Nat.pow_le_pow_right (by decide) (Nat.add_le_add (by omega) hM)))
    rw [batch]
    split
    · apply charge_bound hw (hp (active (Alphabet r))) _
      · exact ih (by omega) _ _ _ (within_child (J := Alphabet r) hp _)
      · intro u
        exact ih (by omega) _ _ _ (within_child (J := Alphabet r) hp _)
    · change 1 ≤ (width R M+2)^(r+1)*(n+1)
      exact Nat.succ_le_of_lt (by positivity)

end HasseCounting
