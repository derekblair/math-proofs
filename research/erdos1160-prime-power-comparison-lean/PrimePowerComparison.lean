import RankedTypeCount
import HigmanOrbits

namespace PrimePowerComparison
open scoped BigOperators

theorem rankExpo (a d : ℕ) (hd : d ≤ a) : d*a*(a-d)/2 ≤ a^3/8 := by
  let b := a-d
  have ha : a=d+b := by dsimp [b]; omega
  have h1 : 4*(d*b) ≤ a*a := by
    rw [ha]
    zify
    nlinarith [sq_nonneg ((d:ℤ)-(b:ℤ))]
  have h2 := Nat.mul_le_mul_left a h1
  have ha1 : 4*(d*a*(a-d)) ≤ a^3 := by
    calc
      _ = a * (4*(d*b)) := by dsimp [b]; ring
      _ ≤ a * (a*a) := h2
      _ = a^3 := by ring
  omega

theorem allRank {p : ℕ} [Fact p.Prime] (a : ℕ)
    {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i = j)
    (hc : ∀ i, Nat.card (G i) = p^a) :
    Finite I ∧ Nat.card I ≤ (a+1)*p^(a^3/8) := by
  classical
  have h (i : I) := FrattiniRank.frattini_rank_card (IsPGroup.of_card (hc i))
  choose d _ hg hm using h
  have hd (i : I) : d i ≤ a :=
    (RankedPresentation.bounded_presentation p (d i) a (hc i) (hg i) (hm i)).1
  let rank (i : I) : Fin (a+1) := ⟨d i, by have := hd i; omega⟩
  let F (j : Fin (a+1)) := { i : I // rank i = j }
  have H (j : Fin (a+1)) : Finite (F j) ∧ Nat.card (F j) ≤ p^(a^3/8) := by
    have hj (i : F j) : d i.val = j.val := congrArg Fin.val i.property
    obtain ⟨fin, bound⟩ := RankedTypeCount.pgroup_types_card a j.val
      (fun i : F j => G i.val) (fun h => Subtype.ext (different h)) (fun i => hc i.val)
      (fun i => hj i ▸ hg i.val) (fun i k hk => hj i ▸ hm i.val k hk)
    exact ⟨fin, bound.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (rankExpo a j.val (by omega)))⟩
  let _ : ∀ j, Finite (F j) := fun j => (H j).1
  refine ⟨Finite.of_equiv _ (Equiv.sigmaFiberEquiv rank),?_⟩
  calc
    Nat.card I = ∑ j, Nat.card (F j) := by
      rw [← Nat.card_sigma]
      exact Nat.card_congr (Equiv.sigmaFiberEquiv rank).symm
    _ ≤ ∑ _ : Fin (a+1), p^(a^3/8) := Finset.sum_le_sum fun j _ => (H j).2
    _ = _ := by simp


theorem ratio53 {p a m : ℕ} (hp : 3 ≤ p) (hm : p^a ≤ 2^m) :
    84*a ≤ 53*m := by
  have h : (2^84)^a ≤ (2^m)^53 := calc
    _ ≤ (3^53)^a := Nat.pow_le_pow_left (by decide) a
    _ ≤ (p^53)^a := Nat.pow_le_pow_left (Nat.pow_le_pow_left hp 53) a
    _ = (p^a)^53 := by rw [← pow_mul, ← pow_mul, mul_comm 53]
    _ ≤ (2^m)^53 := Nat.pow_le_pow_left hm 53
  rw [← pow_mul, ← pow_mul, mul_comm m] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem succ_le_two (a : ℕ) : a+1 ≤ 2^a := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ]; omega

theorem pow8Upper {p a m : ℕ} (hp : 3 ≤ p) (hm : p^a ≤ 2^m) :
    ((a+1)*p^(a^3/8))^8 ≤ 2^(m*a^2+8*m) := by
  have hrat := ratio53 hp hm
  have ha : a ≤ m := by omega
  have h1 : a+1 ≤ 2^m := calc
    a+1 ≤ 2^a := succ_le_two a
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ha
  have hx : (a^3/8)*8 ≤ a * a^2 := by
    rw [show a * a^2 = a^3 by ring]
    omega
  have h2 : (p^(a^3/8))^8 ≤ (2^m)^(a^2) := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 0 < p) hx).trans
      (by rw [pow_mul]; exact Nat.pow_le_pow_left hm _)
  rw [mul_pow]
  calc
    _ ≤ (2^m)^8 * (2^m)^(a^2) := Nat.mul_le_mul (Nat.pow_le_pow_left h1 8) h2
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm m 8, add_comm]


def lowRank (m : ℕ) := m/3
def largeRank (m : ℕ) := m-m/3
def expo (v n : ℕ) := n*(v*(v+1)/2-n)-v*v

theorem expo_scaled (m : ℕ) (hm : 21 ≤ m) :
    2809*m^3+56448*m < 56448*expo (largeRank m) (lowRank m) := by
  let t := m/3-7
  let r := m%3
  have he : m=3*(t+7)+r := by dsimp [t,r]; omega
  have hr : r<3 := by dsimp [r]; omega
  have hn : lowRank m = t+7 := by unfold lowRank; omega
  have hv : largeRank m = 2*(t+7)+r := by unfold largeRank; change m - lowRank m = _; rw [hn]; omega
  rw [hn,hv,he]
  unfold expo
  have cases_r : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases cases_r with h|h|h
  · rw [h]
    try simp only [Nat.add_zero]
    have hc : (2*(t+7)+0)*(2*(t+7)+0+1) =
        2*((2*(t+7)+1)*(t+7)) := by ring
    have ht : (2*(t+7)+0 : ℕ)*(2*(t+7)+0+1)/2 =
        (2*(t+7)+1)*(t+7) := by omega
    try simp only [Nat.add_zero] at ht
    rw [ht]
    have hx : (2*(t+7)+1)*(t+7) =
        (t+7)+(2*t^2+28*t+98) := by ring
    rw [hx, Nat.add_sub_cancel_left]
    have he' : (t+7)*(2*t^2+28*t+98) =
        (2*(t+7)+0)*(2*(t+7)+0) +
          (490+238*t+38*t^2+2*t^3) := by ring
    try simp only [Nat.add_zero] at he'
    rw [he', Nat.add_sub_cancel_left]
    have hf : 56448*(490+238*t+38*t^2+2*t^3) =
        2809*(3*(t+7)+0)^3+56448*(3*(t+7)+0) +
        (459963+2116359*t+552321*t^2+37053*t^3) := by ring
    try simp only [Nat.add_zero] at hf
    rw [hf]
    omega
  · rw [h]
    try simp only [Nat.add_zero]
    have hc : (2*(t+7)+1)*(2*(t+7)+1+1) =
        2*((2*(t+7)+1)*(t+8)) := by ring
    have ht : (2*(t+7)+1 : ℕ)*(2*(t+7)+1+1)/2 =
        (2*(t+7)+1)*(t+8) := by omega
    try simp only [Nat.add_zero] at ht
    rw [ht]
    have hx : (2*(t+7)+1)*(t+8) =
        (t+7)+(2*t^2+30*t+113) := by ring
    rw [hx, Nat.add_sub_cancel_left]
    have he' : (t+7)*(2*t^2+30*t+113) =
        (2*(t+7)+1)*(2*(t+7)+1) +
          (566+263*t+40*t^2+2*t^3) := by ring
    try simp only [Nat.add_zero] at he'
    rw [he', Nat.add_sub_cancel_left]
    have hf : 56448*(566+263*t+40*t^2+2*t^3) =
        2809*(3*(t+7)+1)^3+56448*(3*(t+7)+1) +
        (797480+2440476*t+589374*t^2+37053*t^3) := by ring
    try simp only [Nat.add_zero] at hf
    rw [hf]
    omega
  · rw [h]
    try simp only [Nat.add_zero]
    have hc : (2*(t+7)+2)*(2*(t+7)+2+1) =
        2*((2*(t+7)+3)*(t+8)) := by ring
    have ht : (2*(t+7)+2 : ℕ)*(2*(t+7)+2+1)/2 =
        (2*(t+7)+3)*(t+8) := by omega
    try simp only [Nat.add_zero] at ht
    rw [ht]
    have hx : (2*(t+7)+3)*(t+8) =
        (t+7)+(2*t^2+32*t+129) := by ring
    rw [hx, Nat.add_sub_cancel_left]
    have he' : (t+7)*(2*t^2+32*t+129) =
        (2*(t+7)+2)*(2*(t+7)+2) +
          (647+289*t+42*t^2+2*t^3) := by ring
    try simp only [Nat.add_zero] at he'
    rw [he', Nat.add_sub_cancel_left]
    have hf : 56448*(647+289*t+42*t^2+2*t^3) =
        2809*(3*(t+7)+2)^3+56448*(3*(t+7)+2) +
        (1046449+2770479*t+626427*t^2+37053*t^3) := by ring
    try simp only [Nat.add_zero] at hf
    rw [hf]
    omega


theorem expo_strict {p a m : ℕ} (hp : 3 ≤ p) (hm : p^a ≤ 2^m) (h21 : 21 ≤ m) :
    m*a^2+8*m < 8*expo (largeRank m) (lowRank m) := by
  have hrat := ratio53 hp hm
  have h := Nat.mul_le_mul hrat hrat
  have hs : 7056*(a*a) ≤ 2809*(m*m) := by
    convert h using 1 <;> ring
  have H := Nat.mul_le_mul_left m hs
  have H' : 7056*(m*a^2+8*m) ≤ 2809*m^3+56448*m := by
    calc
      _ = m*(7056*(a*a)) + 56448*m := by ring
      _ ≤ m*(2809*(m*m)) + 56448*m := Nat.add_le_add_right H _
      _ = _ := by ring
  have hE := H'.trans_lt (expo_scaled m h21)
  omega

def rankEmb (m : ℕ) : Fin (lowRank m) ↪ Fin (largeRank m) :=
  Fin.castLEEmb (by unfold lowRank largeRank; omega)

noncomputable abbrev DyadicTypes (m : ℕ) := Higman.familyTypes (rankEmb m)
noncomputable abbrev DyadicGroup (m : ℕ) (i : DyadicTypes m) := Higman.familyGroup (rankEmb m) i

theorem DyadicOrder (m : ℕ) (i : DyadicTypes m) :
    Nat.card (DyadicGroup m i) = 2^m := by
  rw [Higman.familyGroup_order]
  congr 1
  unfold largeRank lowRank
  omega

theorem DyadicDistinct (m : ℕ) {i j : DyadicTypes m}
    (e : DyadicGroup m i ≃* DyadicGroup m j) : i=j :=
  Higman.familyGroup_pairwise _ e

theorem upper_lt_constructed {p a m : ℕ} (hp : 3 ≤ p) (hm : p^a ≤ 2^m) (h21 : 21 ≤ m) :
    (a+1)*p^(a^3/8) < Nat.card (DyadicTypes m) := by
  have hpow := (pow8Upper hp hm).trans_lt
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (expo_strict hp hm h21))
  have hpow' : ((a+1)*p^(a^3/8))^8 < (2^expo (largeRank m) (lowRank m))^8 := by
    rw [← pow_mul, mul_comm (expo (largeRank m) (lowRank m)) 8]
    exact hpow
  have h : (a+1)*p^(a^3/8) < 2^expo (largeRank m) (lowRank m) :=
    (Nat.pow_lt_pow_iff_left (by decide : 8 ≠ 0)).mp hpow'
  exact h.trans_le (Higman.higman_exp_lower (rankEmb m))

/-- Strict comparison with an actual realized family of pairwise nonisomorphic
class-two groups of order 2^m, for any family of groups of odd prime-power order. -/
theorem oddPrimePowerComparison {p a m : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (hm : p^a ≤ 2^m) (h21 : 21 ≤ m)
    {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (different : ∀ {i j}, Nonempty (G i ≃* G j) → i = j)
    (hc : ∀ i, Nat.card (G i) = p^a) :
    Finite I ∧ Nat.card I < Nat.card (DyadicTypes m) := by
  obtain ⟨hf,h⟩ := allRank a G different hc
  exact ⟨hf,h.trans_lt (upper_lt_constructed hp hm h21)⟩

end PrimePowerComparison
