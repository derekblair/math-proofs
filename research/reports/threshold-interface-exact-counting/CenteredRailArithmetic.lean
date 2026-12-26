import Std
namespace CenteredRail

def bit (z : Int) : Int := if 0 ≤ z then 1 else 0

def rail (K delta h : Int) : Int × Int :=
  (bit (K*delta + h), bit (K*delta - h))

theorem lower (K delta h : Int) (hk : 0 < K)
    (hd : delta < 0) (hl : -K < h) (hu : h < K) :
    rail K delta h = (0,0) := by
  have hp := Int.mul_le_mul_of_nonneg_left (show delta ≤ -1 by omega) (show 0 ≤ K by omega)
  simp only [Int.mul_neg, Int.mul_one] at hp
  have ha : ¬ 0 ≤ K*delta+h := by omega
  have hb : ¬ 0 ≤ K*delta-h := by omega
  simp [rail, bit, ha] <;> omega

theorem upper (K delta h : Int) (hk : 0 < K)
    (hd : 0 < delta) (hl : -K < h) (hu : h < K) :
    rail K delta h = (1,1) := by
  have hp := Int.mul_le_mul_of_nonneg_left (show 1 ≤ delta by omega) (show 0 ≤ K by omega)
  simp only [Int.mul_one] at hp
  have ha : 0 ≤ K*delta+h := by omega
  have hb : 0 ≤ K*delta-h := by omega
  simp [rail, bit, ha] <;> omega

theorem center (K q : Int) :
    rail K 0 (2*q+1) = (bit q, 1-bit q) := by
  by_cases h : 0 ≤ q
  · have hp : 0 ≤ 2*q+1 := by omega
    have hn : ¬ 0 ≤ -(2*q+1) := by omega
    simp [rail, bit, h, hp] <;> omega
  · have hp : ¬ 0 ≤ 2*q+1 := by omega
    have hn : 0 ≤ -(2*q+1) := by omega
    simp [rail, bit, h, hp] <;> omega

def railTotal (l : List (Int × Int)) : Int :=
  (l.map (fun p => p.1+p.2)).sum

theorem centerTotal (K : Int) (qs : List Int) :
    railTotal (qs.map (fun q => rail K 0 (2*q+1))) = (qs.length : Int) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, railTotal, List.sum_cons, List.length_cons, Int.natCast_succ] at *
    rw [center]
    omega

theorem lowerTotal (K delta : Int) (hs : List Int)
    (hk : 0 < K) (hd : delta < 0)
    (hb : ∀ h ∈ hs, -K < h ∧ h < K) :
    railTotal (hs.map (rail K delta)) = 0 := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    have b := hb h (by simp)
    have rest : ∀ z ∈ hs, -K < z ∧ z < K := fun z hz => hb z (by simp [hz])
    simp only [List.map_cons, railTotal, List.sum_cons]
    rw [lower K delta h hk hd b.1 b.2]
    have e := ih rest
    simp [railTotal] at e
    simp [e]

theorem upperTotal (K delta : Int) (hs : List Int)
    (hk : 0 < K) (hd : 0 < delta)
    (hb : ∀ h ∈ hs, -K < h ∧ h < K) :
    railTotal (hs.map (rail K delta)) = 2*(hs.length : Int) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    have b := hb h (by simp)
    have rest : ∀ z ∈ hs, -K < z ∧ z < K := fun z hz => hb z (by simp [hz])
    simp only [List.map_cons, railTotal, List.sum_cons, List.length_cons, Int.natCast_succ]
    rw [upper K delta h hk hd b.1 b.2]
    have e := ih rest
    simp only [railTotal] at e
    simp only
    rw [e]
    omega

theorem signedPair (K a v : Int) :
    (K+a)*v + (K-a)*(1-v) = K + (2*v-1)*a := by
  simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_one, Int.mul_assoc]
  have e : a*v = v*a := Int.mul_comm a v
  omega

theorem positiveNear (K a D B : Int) (hd : 1 ≤ D) (hb : 0 ≤ B)
    (hk : D*B < K) (hlo : -B ≤ a) (hhi : a ≤ B) :
    0 < K+a ∧ D*a < K ∧ -K < D*a := by
  have h1 := Int.mul_le_mul_of_nonneg_left hhi (show 0 ≤ D by omega)
  have h2 := Int.mul_le_mul_of_nonneg_left hlo (show 0 ≤ D by omega)
  rw [Int.mul_neg] at h2
  have h3 := Int.mul_le_mul_of_nonneg_left hd hb
  rw [Int.mul_one, Int.mul_comm B D] at h3
  omega

#print axioms lower
#print axioms upper
#print axioms center
#print axioms centerTotal
#print axioms lowerTotal
#print axioms upperTotal
#print axioms signedPair
#print axioms positiveNear
end CenteredRail
