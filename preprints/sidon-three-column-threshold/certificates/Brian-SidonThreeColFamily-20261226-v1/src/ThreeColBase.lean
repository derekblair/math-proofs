import Mathlib
namespace ThreeCol

theorem radix_unique (q a b c d : ℤ) (hq : 0<q) (ha : 0≤a ∧ a<q)
    (hc : 0≤c ∧ c<q) (h : a+q*b=c+q*d) : a=c ∧ b=d := by
  rcases lt_trichotomy b d with hlt|he|hgt
  · have hm := mul_le_mul_of_nonneg_left (show b+1≤d by omega) hq.le
    nlinarith
  · exact ⟨by subst d;omega,he⟩
  · have hm := mul_le_mul_of_nonneg_left (show d+1≤b by omega) hq.le
    nlinarith

theorem gap_three (q u v u' v' : ℤ) (hq : 3≤q)
    (hu : 0≤u ∧ u<3) (_hv : 0≤v ∧ v<3)
    (hu' : 0≤u' ∧ u'<3) (_hv' : 0≤v' ∧ v'<3)
    (hlt : u+q*v<u'+q*v')
    (hm : (u'+q*v'-(u+q*v))%3=0) :
    q-q%3 ≤ u'+q*v'-(u+q*v) := by
  have hvlt : v<v' := by
    by_contra hn
    have hmul := mul_le_mul_of_nonneg_left (show v'≤v by omega) (show 0≤q by omega)
    have hc : 0<u'+q*v'-(u+q*v) ∧ u'+q*v'-(u+q*v)≤2 := by constructor <;> linarith [hu.1,hu'.2]
    omega
  have hmul := mul_le_mul_of_nonneg_left (show v+1≤v' by omega) (show 0≤q by omega)
  have hc : q-2≤u'+q*v'-(u+q*v) := by nlinarith [hu.2,hu'.1]
  omega

theorem twoLayer_unique (q b x y x' y' u v u' v' : ℤ)
    (hq : 3≤q) (hb : 0<b) (hcop : b%3=1 ∨ b%3=2)
    (hsep : 3*(q*q-1)<b*(q-q%3))
    (hx : 0≤x ∧ x<q) (hy : 0≤y ∧ y<q)
    (hx' : 0≤x' ∧ x'<q) (hy' : 0≤y' ∧ y'<q)
    (hu : 0≤u ∧ u<3) (hv : 0≤v ∧ v<3)
    (hu' : 0≤u' ∧ u'<3) (hv' : 0≤v' ∧ v'<3)
    (he : 3*(x+q*y)+b*(u+q*v)=3*(x'+q*y')+b*(u'+q*v')) :
    x=x' ∧ y=y' ∧ u=u' ∧ v=v' := by
  let s := u+q*v
  let t := u'+q*v'
  let w := x+q*y
  let z := x'+q*y'
  change 3*w+b*s=3*z+b*t at he
  have hfac : b*(s-t)=3*(z-w) := by nlinarith [he]
  have hres : b%3=b-3*(b/3) := by omega
  have hh : (b%3)*(s-t)=3*(z-w-(b/3)*(s-t)) := by
    rw [hres]
    calc
      (b-3*(b/3))*(s-t)=b*(s-t)-3*((b/3)*(s-t)) := by ring
      _=3*(z-w-(b/3)*(s-t)) := by rw [hfac];ring
  have hmod : (s-t)%3=0 := by
    rcases hcop with hc|hc <;> rw [hc] at hh <;> omega
  have hmul1 := mul_le_mul_of_nonneg_left (show y≤q-1 by omega) (show 0≤q by omega)
  have hmul2 := mul_le_mul_of_nonneg_left (show y'≤q-1 by omega) (show 0≤q by omega)
  have hw : 0≤w ∧ w≤q*q-1 := by
    dsimp [w]
    constructor
    · exact add_nonneg hx.1 (mul_nonneg (by omega) hy.1)
    · nlinarith [hx.2]
  have hz : 0≤z ∧ z≤q*q-1 := by
    dsimp [z]
    constructor
    · exact add_nonneg hx'.1 (mul_nonneg (by omega) hy'.1)
    · nlinarith [hx'.2]
  have hst : s=t := by
    rcases lt_trichotomy s t with hlt|heq|hgt
    · have hgap := gap_three q u v u' v' hq hu hv hu' hv' hlt (show (t-s)%3=0 by omega)
      have hgap' : q - q % 3 ≤ t - s := hgap
      have hm := mul_le_mul_of_nonneg_left hgap' hb.le
      have hf : b*(t-s)=3*(w-z) := by
        calc b*(t-s) = -(b*(s-t)) := by ring
             _ = 3*(w-z) := by rw [hfac];ring
      have hbound : b*(t-s)≤3*(q*q-1) := by rw [hf];omega
      exact False.elim (not_lt_of_ge (le_trans hm hbound) hsep)
    · exact heq
    · have hgap := gap_three q u' v' u v hq hu' hv' hu hv hgt hmod
      have hgap' : q - q % 3 ≤ s - t := hgap
      have hm := mul_le_mul_of_nonneg_left hgap' hb.le
      have hbound : b*(s-t)≤3*(q*q-1) := by rw [hfac];omega
      exact False.elim (not_lt_of_ge (le_trans hm hbound) hsep)
  have hwz : w=z := by rw [hst] at he;omega
  have hxys := radix_unique q x y x' y' (by omega) hx hx' hwz
  have huvs := radix_unique q u v u' v' (by omega) ⟨hu.1,by omega⟩ ⟨hu'.1,by omega⟩ hst
  exact ⟨hxys.1,hxys.2,huvs.1,huvs.2⟩
end ThreeCol
#print axioms ThreeCol.radix_unique
#print axioms ThreeCol.gap_three
#print axioms ThreeCol.twoLayer_unique

