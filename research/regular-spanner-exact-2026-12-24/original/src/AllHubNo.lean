import FiniteHubNo
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
namespace HubEndpointCheck
theorem cr_le_iff (n a : ℕ) : cr n≤a ↔ n≤a*a := by
  unfold cr
  dsimp only
  split
  · rename_i h
    constructor
    · intro ha
      rw [←h]
      exact Nat.mul_self_le_mul_self ha
    · intro ha
      rw [←h] at ha
      exact Nat.mul_self_le_mul_self_iff.mp ha
  · rename_i h
    have hn : n.sqrt*n.sqrt<n := lt_of_le_of_ne (Nat.sqrt_le n) h
    constructor
    · intro ha
      exact le_trans (Nat.lt_succ_sqrt n).le (Nat.mul_self_le_mul_self ha)
    · intro ha
      have hh : n.sqrt<a := by
        by_contra! hh
        exact (not_le_of_gt hn) (le_trans ha (Nat.mul_self_le_mul_self hh))
      omega
theorem square_parity (a : ℕ) : a*a%4=0 ∨ a*a%4=1 := by
  rw [Nat.mul_mod]
  have h : a%4<4 := Nat.mod_lt _ (by decide)
  interval_cases (a%4) <;> decide
theorem Mstar_le_iff (n a : ℕ) : cr (2*n)≤a ↔ n≤2*(a*a/4) := by
  rw [cr_le_iff]
  have h := Nat.mod_add_div (a*a) 4
  rcases square_parity a with hs|hs <;> omega
abbrev B (p r b : ℕ) : Prop :=
  (0:ℤ)≤(p:ℤ)*(4*(b:ℤ)-r+p-1)+(b:ℤ)*((b:ℤ)-1)
theorem beta_spec {p r : ℕ} (hp : 3≤p) (hr : r≤2*p-3) :
    1≤beta p r ∧ beta p r≤p ∧ B p r (beta p r) ∧
      ∀ b : ℕ,1≤b → b<beta p r → ¬B p r b := by
  let pred := fun b : ℕ => decide (B p r b)
  have hbp : B p r p := by
    unfold B
    have hpr : (r:ℤ)+3≤2*(p:ℤ) := by exact_mod_cast (show r+3≤2*p by omega)
    have hpI : (3:ℤ)≤p := by exact_mod_cast hp
    have h₁ : 0≤4*(p:ℤ)-r+p-1 := by linarith
    have h₂ : 0≤(p:ℤ)-1 := by linarith
    positivity
  have hb : beta p r=((List.range' 1 p).find? pred).getD (p+1) := by
    unfold beta pred B
    rw [List.range_eq_range',← List.range'_succ_left]
  cases h : (List.range' 1 p).find? pred with
  | none =>
    have hh := List.find?_range'_eq_none.mp h
    have := hh p (by omega) (by omega)
    simp [pred,hbp] at this
  | some b =>
    have hb' := List.find?_range'_eq_some.mp h
    rw [hb,h]
    dsimp only [Option.getD]
    rw [List.mem_range'_1] at hb'
    refine ⟨hb'.2.1.1,by omega,?_ ,?_⟩
    · simpa [pred] using hb'.1
    · intro b' hb'1 hlt
      have hh := hb'.2.2 b' hb'1 hlt
      simpa [pred] using hh
#print axioms cr_le_iff
#print axioms square_parity
#print axioms Mstar_le_iff
#print axioms beta_spec

theorem foldMin_spec (xs : List ℕ) (i : ℕ) (f : ℕ→ℕ) :
    let v := xs.foldl (fun a k => min a (f k)) i;
    v ≤ i ∧ (∀ k ∈ xs, v ≤ f k) ∧ (v = i ∨ ∃ k ∈ xs, v = f k) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have H := ih (min i (f x))
    dsimp only at H
    refine ⟨le_trans H.1 (min_le_left _ _),?_,?_⟩
    · intro k hk
      rcases hk with rfl|hk
      · exact le_trans H.1 (min_le_right _ _)
      · exact H.2.1 _ hk
    · rcases H.2.2 with he|⟨k,hk,he⟩
      · rcases le_total i (f x) with hi|hi
        · left; simpa [min_eq_left hi] using he
        · right; exact ⟨x,Or.inl rfl,by simpa [min_eq_right hi] using he⟩
      · right; exact ⟨k,Or.inr hk,he⟩
theorem strip_spec {p j : ℕ} (hp : 3≤p) (hl : 3*p≤j) (hr : j≤4*p-3) :
    let r:=j-2*p
    let F:=fun a : ℕ=>a+cr (2*p*(r-a))-1-r
    strip p j≤beta p r ∧ (∀ k<p,strip p j≤F k) ∧
      (strip p j=beta p r ∨ ∃ k<p,strip p j=F k) := by
  have h : 3≤p ∧ 3*p≤j ∧ j≤4*p-3 := ⟨hp,hl,hr⟩
  unfold strip
  rw [ite_eq_left h]
  dsimp only
  have H := foldMin_spec (List.range p) (beta p (j-2*p))
    (fun a => a+cr (2*p*(j-2*p-a))-1-(j-2*p))
  simpa only [List.mem_range] using H
theorem alpha_nonneg {p r a : ℕ} (_hp : 2≤p) (hr : p≤r) (hr' : r<2*p) (ha : a<p) :
    r+1≤a+cr (2*p*(r-a)) := by
  have hpos : 0<r-a := by omega
  have hlt : r-a<2*p := by omega
  have hh := Nat.mul_lt_mul_of_pos_right hlt hpos
  have hcr : r-a<cr (2*p*(r-a)) := by
    by_contra! H
    have hs := (cr_le_iff _ _).mp H
    exact (not_le_of_gt hh) hs
  omega
theorem alpha_cast {p r a : ℕ} (hp : 2≤p) (hr : p≤r) (hr' : r<2*p) (ha : a<p) :
    ((a+cr (2*p*(r-a))-1-r:ℕ):ℤ) =
      (a:ℤ)+cr (2*p*(r-a))-1-r := by
  have h := alpha_nonneg hp hr hr' ha
  push_cast [Nat.cast_sub (show 1≤a+cr (2*p*(r-a)) by omega),
    Nat.cast_sub (show r≤a+cr (2*p*(r-a))-1 by omega)]
  ring
theorem last_strip_zero {p r : ℕ} (hp : 2≤p) (hr : r=2*p-2 ∨ r=2*p-1) :
    cr (2*p*r)-1-r=0 := by
  have hr1 : 0<r := by omega
  have hr2 : r<2*p := by omega
  have h1 : r<cr (2*p*r) := by
    by_contra! h
    have hs := (cr_le_iff _ _).mp h
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hr2 hr1)) hs
  have h2 : cr (2*p*r)≤r+1 := by
    apply (cr_le_iff _ _).2
    rcases hr with h|h
    · have hh : r+2=2*p := by omega
      have hm := congrArg (fun k : ℕ=>k*r) hh
      simp only [Nat.add_mul] at hm
      nlinarith only [hm]
    · have hh : r+1=2*p := by omega
      have hm := congrArg (fun k : ℕ=>k*r) hh
      simp only [Nat.add_mul,Nat.one_mul] at hm
      nlinarith only [hm]
  omega
#print axioms foldMin_spec
#print axioms strip_spec
#print axioms alpha_nonneg
#print axioms alpha_cast
#print axioms last_strip_zero

theorem strip_bound_nat (p j : ℕ) : strip p j≤p/6+1 := by
  by_cases H : 3≤p ∧ 3*p≤j ∧ j≤4*p-3
  · obtain ⟨hp,hl,hu⟩:=H
    let r:=j-2*p
    let b:=p/6+1
    have hr : p≤r := by dsimp [r]; omega
    have hru : r≤2*p-3 := by dsimp [r]; omega
    have hb : 1≤b := by dsimp [b]; omega
    have hb' : b≤p := by dsimp [b]; omega
    have hbm : p≤6*b := by dsimp [b]; omega
    have hspec := strip_spec hp hl hu
    change strip p j≤beta p r ∧ (∀ k<p,strip p j≤k+cr (2*p*(r-k))-1-r) ∧ _ at hspec
    by_cases H : 3*r≤5*p
    · have hh : B p r b := by
        unfold B
        have h : 0≤4*(b:ℤ)-r+p-1 := by
          have h' : 4*b+p≥r+1 := by dsimp [b] at *; omega
          have hI : (r:ℤ)+1≤4*(b:ℤ)+p := by exact_mod_cast h'
          linarith
        have hbI : (1:ℤ)≤b := by exact_mod_cast hb
        have hm := mul_nonneg (show (0:ℤ)≤p by positivity) h
        have hn := mul_nonneg (show (0:ℤ)≤b by positivity) (show 0≤(b:ℤ)-1 by linarith)
        linarith
      have hbeta := beta_spec hp hru
      have hβ : beta p r≤b := by
        by_contra! h
        exact hbeta.2.2.2 b hb h hh
      exact le_trans hspec.1 hβ
    · have hcr : cr (2*p*r)≤r+b := by
        apply (cr_le_iff _ _).2
        have hR : 5*(p:ℤ)≤3*(r:ℤ) := by exact_mod_cast (show 5*p≤3*r by omega)
        have hB : (p:ℤ)≤6*(b:ℤ) := by exact_mod_cast hbm
        have hp0 : (0:ℤ)≤p := by positivity
        have hr0 : (0:ℤ)≤r := by positivity
        have hb0 : (0:ℤ)≤b := by positivity
        have h1 := mul_nonneg (show 0≤3*(r:ℤ)-5*p by linarith) hp0
        have h2 := mul_nonneg (show 0≤6*(b:ℤ)-p by linarith) (show 0≤6*(b:ℤ)+p+12*r by positivity)
        have h3 := sq_nonneg (3*(r:ℤ)-5*p)
        have h4 := sq_nonneg (p:ℤ)
        have h5 : 2*(p:ℤ)*r≤((r:ℤ)+b)*((r:ℤ)+b) := by nlinarith only [h1,h2,h3,h4]
        exact_mod_cast h5
      have h0 := hspec.2.1 0 (by omega)
      simp only [Nat.sub_zero,Nat.zero_add] at h0
      omega
  · unfold strip
    rw [ite_eq_right H]
    omega
#print axioms strip_bound_nat

theorem strip_pos_spec {p j : ℕ} (h : 0<strip p j) :
    3≤p ∧ 3*p≤j ∧ j≤4*p-3 ∧ j/(2*p)=1 := by
  by_cases H : 3≤p ∧ 3*p≤j ∧ j≤4*p-3
  · obtain ⟨hp,hl,hu⟩:=H
    refine ⟨hp,hl,hu,?_⟩
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  · unfold strip at h
    rw [ite_eq_right H] at h
    omega

theorem regionI_cr_le {p j : ℕ} (hp : 2≤p) (hj : 3*p≤j) (hD : 1000≤p+j) :
    cr (2*p*j)≤j+1-j/(2*p) := by
  apply (cr_le_iff _ _).2
  let q:=j/(2*p)
  let a:=j+1-q
  change 2*p*j≤a*a
  have hq := Nat.div_mul_le_self j (2*p)
  change q*(2*p)≤j at hq
  have hqj : q≤j := Nat.div_le_self _ _
  have ha : a+q=j+1 := by dsimp [a]; omega
  by_cases hp3 : 3≤p
  · have h6q : 6*q≤j := by
      have hh := Nat.mul_le_mul_left q (show 6≤2*p by omega)
      nlinarith only [hh,hq]
    have ha6 : 5*j≤6*a := by omega
    have hh := Nat.mul_self_le_mul_self ha6
    have hh' := Nat.mul_le_mul_right j (show 72*p≤25*j by omega)
    nlinarith only [hh,hh']
  · have hp2 : p=2 := by omega
    have h4q : 4*q≤j := by simpa [hp2,Nat.mul_comm] using hq
    have ha4 : 3*j≤4*a := by omega
    have hjbig : 64≤9*j := by omega
    have hh := Nat.mul_self_le_mul_self ha4
    have hh' := Nat.mul_le_mul_right j hjbig
    rw [hp2]
    nlinarith only [hh,hh']

theorem regionI_sFor {d p : ℕ} (hp : 2≤p) (hd : 1000≤d+1) (h4 : 4*p≤d+1) :
    let j:=d+1-p
    sFor d p=j-j/(2*p)+strip p j := by
  dsimp
  let j:=d+1-p
  have hj : 3*p≤j := by dsimp [j]; omega
  have hD : 1000≤p+j := by dsimp [j]; omega
  have h := regionI_cr_le hp hj hD
  have hq : j/(2*p)≤j := Nat.div_le_self _ _
  unfold sFor
  change max (cr (2*p*j)) (j+1-j/(2*p)) + strip p j -1 = j-j/(2*p)+strip p j
  rw [max_eq_right h]
  omega
#print axioms strip_pos_spec
#print axioms regionI_cr_le
#print axioms regionI_sFor


theorem regionII_sFor {d p : ℕ} (hp : 2≤p) (hp' : p≤d) (h4 : d+1<4*p) :
    let j:=d+1-p
    (sFor d p:ℝ)≤(j:ℝ)-1 ∨ (sFor d p:ℝ)<Real.sqrt (2*(p:ℝ)*j+1) := by
  dsimp only
  let j:=d+1-p
  let q:=j/(2*p)
  let c:=cr (2*p*j)
  change (sFor d p:ℝ)≤(j:ℝ)-1 ∨ (sFor d p:ℝ)<Real.sqrt (2*(p:ℝ)*j+1)
  have hj : 1≤j := by dsimp [j]; omega
  have hj3 : j<3*p := by dsimp [j]; omega
  have hq : q≤1 := by
    dsimp [q]
    have hh : j/(2*p)<2 := (Nat.div_lt_iff_lt_mul (by omega : 0<2*p)).2 (by omega)
    omega
  have hb : strip p j=0 := by
    unfold strip
    rw [ite_eq_right (by omega : ¬(3≤p ∧ 3*p≤j ∧ j≤4*p-3))]
  have hS : sFor d p=max c (j+1-q)-1 := by
    unfold sFor
    change max c (j+1-q)+strip p j-1=_
    rw [hb,Nat.add_zero]
  have hR : 0≤2*(p:ℝ)*j+1 := by positivity
  have hroot2:=Real.sq_sqrt hR
  have hroot := Real.sqrt_nonneg (2*(p:ℝ)*j+1)
  have hcpos : 1≤c := by
    by_contra! h
    have h0 : c=0 := by omega
    have h' := (cr_le_iff (2*p*j) 0).1 (by simpa [c] using h0.le)
    have hmul : 0<2*p*j := by positivity
    omega
  by_cases H : j+1-q≤c
  · rw [hS,max_eq_left H]
    right
    have hlt : (c-1)*(c-1)<2*p*j := by
      apply lt_of_not_ge
      intro hh
      have hh' := (cr_le_iff _ _).2 hh
      change c≤c-1 at hh'
      omega
    have hltR : ((c-1:ℕ):ℝ)*((c-1:ℕ):ℝ)<2*(p:ℝ)*j := by exact_mod_cast hlt
    by_contra! hh
    have hh' := mul_le_mul hh hh hroot (by positivity : 0≤((c-1:ℕ):ℝ))
    nlinarith only [hh',hltR,hroot2]
  · rw [hS,max_eq_right (le_of_lt (lt_of_not_ge H))]
    by_cases hq0 : q=0
    · right
      have hj2 : j<2*p := by
        by_contra! hh
        have h := (Nat.le_div_iff_mul_le (by omega : 0<2*p)).2 (show 1*(2*p)≤j by omega)
        change 1≤q at h
        omega
      have hs : ((j+1-q)-1)=j := by omega
      rw [hs]
      have hlt : j*j<2*p*j := Nat.mul_lt_mul_of_pos_right hj2 (by omega)
      have hltR : (j:ℝ)*(j:ℝ)<2*(p:ℝ)*j := by exact_mod_cast hlt
      by_contra! hh
      have hh' := mul_le_mul hh hh hroot (by positivity : 0≤(j:ℝ))
      nlinarith only [hh',hltR,hroot2]
    · left
      have hqe : q=1 := le_antisymm hq (Nat.pos_of_ne_zero hq0)
      have he : ((j+1-q)-1)=j-1 := by rw [hqe,Nat.add_sub_cancel]
      rw [he,Nat.cast_sub hj]
      norm_num
#print axioms regionII_sFor
end HubEndpointCheck

namespace HubLarge
open Real
theorem sqrtD_lower {D : ℝ} (hD : 1000≤D) : 30≤√D := by
  have h : 0≤D := by linarith
  have hs := Real.sq_sqrt h
  have h0 := Real.sqrt_nonneg D
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn.le) (show 0≤30+√D by linarith)]
theorem mix_bound {D p : ℝ} (hD : 1000≤D) (hp : 0<p) :
    √(p*D)+D/p≥(11/2:ℝ)*√D := by
  let x:=√p
  let y:=√D
  have hx : 0≤x := Real.sqrt_nonneg p
  have hy : 30≤y := sqrtD_lower hD
  have hx2 : x^2=p := Real.sq_sqrt hp.le
  have hy2 : y^2=D := Real.sq_sqrt (by linarith)
  have hpoly : 0≤x^3-(11/2:ℝ)*x^2+y := by
    have hh : 0≤(x-11/3)^2*(x+11/6) := by positivity
    nlinarith only [hh,hy]
  have hh : 0≤y*(x^3-(11/2:ℝ)*x^2+y) :=
    mul_nonneg (by linarith) hpoly
  rw [Real.sqrt_mul hp.le]
  change (11/2:ℝ)*y≤x*y+D/p
  have H : ((11/2:ℝ)*y-x*y)*p≤D := by
    rw [←hx2,←hy2]
    nlinarith only [hh]
  have Hd := (le_div_iff₀ hp).2 H
  linarith
theorem amgm_tau {D p : ℝ} (hD : 0≤D) (hp : 0<p) :
    2*√D≤2*p+D/(2*p) := by
  have hs := Real.sq_sqrt hD
  have hp2 : 0<2*p := by positivity
  have H : (2*√D-2*p)*(2*p)≤D := by nlinarith [sq_nonneg (2*p-√D)]
  have Hd := (le_div_iff₀ hp2).2 H
  linarith
theorem cap_I_zero {D p s X T N : ℝ} (hD : 1000≤D) (hp : 0<p) (hp4 : p≤D/4)
    (_hN : 0≤N) (hNu : N≤D+p) (hNs : s≤N)
    (hs : (7/10:ℝ)*D≤s)
    (hX : √(p*D)+D/p-1≤X)
    (hT : 2*p+D/(2*p)-5/2≤T+1) :
    4*N*(D-1)<X*(T*s+N) := by
  let y:=√D
  have hy : 30≤y := sqrtD_lower hD
  have hy2 : y*y=D := by simpa [pow_two] using Real.sq_sqrt (show 0≤D by linarith)
  have hX' : (27/5:ℝ)*y≤X := by have H:=mix_bound hD hp; dsimp [y] at *; linarith
  have hT' : (19/10:ℝ)*y≤T+1 := by have H:=amgm_tau (show 0≤D by linarith) hp; dsimp [y] at *; linarith
  have hX0 : 0≤X := by linarith
  have hp0 : 0≤(T+1) := by linarith
  have hs0 : 0≤s := by linarith
  have hp1 : (T+1)*s≤T*s+N := by linarith
  have h1 := mul_le_mul hX' hT' (show 0≤(19/10:ℝ)*y by positivity) hX0
  have h2 : (513/50:ℝ)*D≤X*(T+1) := by nlinarith only [h1,hy2]
  have h3 := mul_le_mul h2 hs (show 0≤(7/10:ℝ)*D by positivity) (by positivity : 0≤X*(T+1))
  have h4 := mul_le_mul_of_nonneg_left hp1 hX0
  have hNu' : N≤(5/4:ℝ)*D := by linarith
  have h5 := mul_le_mul_of_nonneg_right hNu' (show 0≤D-1 by linarith)
  nlinarith only [h3,h4,h5,hD]
theorem cap_I_pos {D p s X T N : ℝ} (hD : 1000≤D) (hp4 : p≤D/4)
    (hN : 0≤N) (hNu : N≤D+p)
    (hs : (7/10:ℝ)*D≤s) (hX : (9/25:ℝ)*D≤X) (hT : (9/25:ℝ)*D≤T) :
    4*N*(D-1)<X*(T*s+N) := by
  have hX0 : 0≤X := by linarith
  have hT0 : 0≤T := by linarith
  have hs0 : 0≤s := by linarith
  have h1 := mul_le_mul hX hT (show 0≤(9/25:ℝ)*D by positivity) hX0
  have h2 : (81/625:ℝ)*D^2≤X*T := by nlinarith only [h1]
  have h3 := mul_le_mul h2 hs (show 0≤(7/10:ℝ)*D by positivity) (by positivity : 0≤X*T)
  have h4 := mul_nonneg hX0 hN
  have hNu' : N≤(5/4:ℝ)*D := by linarith
  have h5 := mul_le_mul_of_nonneg_right hNu' (show 0≤D-1 by linarith)
  have h6 := mul_nonneg (show 0≤D-1000 by linarith) (sq_nonneg D)
  nlinarith only [h3,h4,h5,h6,hD]
theorem cap_I_L {D p Delta X T N : ℝ} (hD : 1000≤D) (hp4 : p≤D/4)
    (hN : 0≤N) (hNu : N≤D+p) (hΔ : (7/10:ℝ)*D≤Delta)
    (hX : (7/10:ℝ)*D≤X) (hT : 43≤T) :
    4*N*(D-1)<X*(T*Delta+N) := by
  have hX0 : 0≤X := by linarith
  have hT0 : 0≤T := by linarith
  have h1 := mul_le_mul hX hT (by norm_num : (0:ℝ)≤43) hX0
  have h2 : (301/10:ℝ)*D≤X*T := by nlinarith only [h1]
  have h3 := mul_le_mul h2 hΔ (show 0≤(7/10:ℝ)*D by positivity) (by positivity : 0≤X*T)
  have h4 := mul_nonneg hX0 hN
  have hNu' : N≤(5/4:ℝ)*D := by linarith
  have h5 := mul_le_mul_of_nonneg_right hNu' (show 0≤D-1 by linarith)
  nlinarith only [h3,h4,h5,hD]
theorem cap_II {D Delta X T N : ℝ} (hD : 1000≤D)
    (hΔ : D/4≤Delta) (hT : D/4≤T) (hX : D/25≤X) (hN : N=T+Delta) :
    4*N*(D-1)<X*(T*Delta+N) := by
  have hΔ0 : 0<Delta := by linarith
  have hT0 : 0<T := by linarith
  have hX0 : 0<X := by linarith
  have hN0 : 0≤N := by linarith
  have h1 := mul_le_mul_of_nonneg_right hΔ hT0.le
  have h2 := mul_le_mul_of_nonneg_right hT hΔ0.le
  have hXN : 0≤X*N := by positivity
  have hXT := mul_le_mul_of_nonneg_right (show (40:ℝ)≤X by linarith) (show 0≤T*Delta by positivity)
  have hpos : 0<T*Delta := by positivity
  have hDN : D*N=D*T+D*Delta := by rw [hN]; ring
  nlinarith only [h1,h2,hDN,hN0,hXT,hXN,hpos]
#print axioms sqrtD_lower
#print axioms mix_bound
#print axioms amgm_tau
#print axioms cap_I_zero
#print axioms cap_I_pos
#print axioms cap_I_L
#print axioms cap_II

theorem F_bound {x : ℝ} (hx : 1/4≤x) (hx1 : x≤1) :
    (1/25:ℝ)≤2-2*x+√x-2*√(2*x*(1-x)) := by
  have hx0 : 0≤x := by linarith
  have h0 : 0≤2*(1-x) := by linarith
  let a:=√x
  let b:=√(2*(1-x))
  have ha : 0≤a := Real.sqrt_nonneg _
  have hb : 0≤b := Real.sqrt_nonneg _
  have ha2 : a^2=x := Real.sq_sqrt hx0
  have hb2 : b^2=2*(1-x) := Real.sq_sqrt h0
  have hab : √(2*x*(1-x))=a*b := by
    rw [show 2*x*(1-x)=x*(2*(1-x)) by ring,Real.sqrt_mul hx0]
  rw [hab]
  change (1/25:ℝ)≤2-2*x+a-2*(a*b)
  have hidentity : 2-2*x+a-2*(a*b)=(b-a)^2+a-x := by nlinarith only [ha2,hb2]
  rw [hidentity]
  by_cases H : x≤9/10
  · have hsq : (x+1/25)^2≤x := by
      have hh := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr H)
      nlinarith only [hh,H]
    have hA : x+1/25≤a := by
      apply nonneg_le_nonneg_of_sq_le_sq ha
      nlinarith only [ha2,hsq]
    nlinarith [sq_nonneg (b-a)]
  · have hA : (9/10:ℝ)≤a := by
      apply nonneg_le_nonneg_of_sq_le_sq ha
      nlinarith only [ha2,H]
    have hB : b≤9/20 := by
      apply nonneg_le_nonneg_of_sq_le_sq (by norm_num : 0≤(9/20:ℝ))
      nlinarith only [hb2,H]
    have hAx : x≤a := by
      apply nonneg_le_nonneg_of_sq_le_sq ha
      nlinarith only [ha2,mul_nonneg hx0 (sub_nonneg.mpr hx1)]
    have hh : (9/20:ℝ)^2≤(a-b)^2 := by
      exact (sq_le_sq₀ (by norm_num : (0:ℝ)≤9/20) (by linarith : 0≤a-b)).2 (by linarith)
    nlinarith only [hh,hAx]
#print axioms F_bound

theorem rho_sqrt {D p r : ℝ} (hD : 0≤D) (hp : 0<p) (hr : 1≤r) 
    (hc : p*(D-p)≤r*(2*p+r-1)) : √(p*D)<p+r := by
  have hs : 0≤√(p*D) := Real.sqrt_nonneg _
  have hh : p*D<(p+r)^2 := by nlinarith
  have hpos : 0≤p+r := by linarith
  by_contra! H
  have hsq := (sq_le_sq₀ hpos hs).2 H
  have hf : 0≤p*D := mul_nonneg hp.le hD
  rw [Real.sq_sqrt hf] at hsq
  linarith

theorem regionI_bound {D p q b r s : ℝ} (hD : 1000≤D)
    (hp : 2≤p) (hp4 : p≤D/4)
    (hr : 1≤r) (hrs : r≤s-1)
    (hq : q≤(D-p)/(2*p)) (hqu : (D-p)/(2*p)<q+1)
    (hq1 : 1≤q) (hb : 0≤b) (hbu : b≤p/6+1)
    (hbp : b>0 → D/5<p ∧ q=1)
    (hs : s=D-p-q+b)
    (hc : p*(D-p)≤r*(2*p+r-1)) :
    let N:=D+p-2
    let X:=2*D-2*s-p+r+2
    let Delta:=max s (p+r-1)
    let T:=N-Delta
    8≤Delta ∧ 4≤T ∧ 4*N*(D-1)<X*(T*Delta+N) := by
  dsimp
  have hp0 : 0<p := by linarith
  have hD0 : 0≤D := by linarith
  have hn : 0≤D+p-2 := by linarith
  have hNu : D+p-2≤D+p := by linarith
  have hqprod := (le_div_iff₀ (show 0<2*p by positivity)).1 hq
  have hquprod := (div_lt_iff₀ (show 0<2*p by positivity)).1 hqu
  have hcomp : p+D/(2*p)≤D/4+2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hp4)
    have hh' : D≤(D/4+2-p)*(2*p) := by nlinarith only [hh]
    have h' := (div_le_iff₀ (show 0<2*p by positivity)).2 hh'
    linarith
  have hq' : q≤D/(2*p)-1/2 := by
    have he : (D-p)/(2*p)=D/(2*p)-1/2 := by field_simp
    linarith
  have hqu' : D/(2*p)-3/2<q := by
    have he : (D-p)/(2*p)=D/(2*p)-1/2 := by field_simp
    linarith
  have hslo : (7/10:ℝ)*D≤s := by linarith
  have hroot : √(p*D)<p+r := rho_sqrt hD0 hp0 hr hc
  have hs8 : 8≤s := by linarith
  by_cases hcap : p+r-1≤s
  · rw [max_eq_left hcap]
    by_cases hb0 : b=0
    · have hX : √(p*D)+D/p-1≤2*D-2*s-p+r+2 := by
        have he : D/p=2*(D/(2*p)) := by field_simp
        linarith
      have hT : 2*p+D/(2*p)-5/2≤(D+p-2-s)+1 := by linarith
      have hT4 : 4≤D+p-2-s := by
        linarith [amgm_tau hD0 hp0,sqrtD_lower hD]
      exact ⟨hs8,hT4,cap_I_zero hD hp0 hp4 hn hNu (by linarith) hslo hX hT⟩
    · have hbp' := hbp (lt_of_le_of_ne hb (Ne.symm hb0))
      obtain ⟨hp5,hqeq⟩ := hbp'
      have hroot' : (445/1000:ℝ)*D≤√(p*D) := by
        apply nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
        have hh := Real.sq_sqrt (mul_nonneg hp0.le hD0)
        nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hp5.le) hD0]
      have hX : (9/25:ℝ)*D≤2*D-2*s-p+r+2 := by linarith
      have hT : (9/25:ℝ)*D≤D+p-2-s := by linarith
      exact ⟨hs8,by linarith,cap_I_pos hD hp4 hn hNu hslo hX hT⟩
  · push Not at hcap
    rw [max_eq_right hcap.le]
    have hdelta : (7/10:ℝ)*D≤p+r-1 := by linarith
    have hX : (7/10:ℝ)*D≤2*D-2*s-p+r+2 := by linarith
    have hT : 43≤D+p-2-(p+r-1) := by
      by_cases hb0 : b=0
      · have hm : (89/2:ℝ)≤p+D/(2*p) := by
          have hh : (89/2-p)* (2*p)≤D := by nlinarith [sq_nonneg (p-89/4)]
          have h' := (le_div_iff₀ (show 0<2*p by positivity)).2 hh
          linarith
        linarith
      · have ⟨hp5,hqeq⟩ := hbp (lt_of_le_of_ne hb (Ne.symm hb0))
        linarith
    exact ⟨by linarith,by linarith,cap_I_L hD hp4 hn hNu hdelta hX hT⟩
#print axioms rho_sqrt
#print axioms regionI_bound

theorem regionII_bound {D p r s : ℝ} (hD : 1000≤D)
    (hp : 2≤p) (hp4 : D/4<p) (hpu : p≤D-1)
    (hr : 1≤r) (hrs : r≤s-1)
    (hs : s≤D-p-1 ∨ s<√(2*p*(D-p)+1))
    (hc : p*(D-p)≤r*(2*p+r-1)) :
    let N:=D+p-2
    let X:=2*D-2*s-p+r+2
    let Delta:=max s (p+r-1)
    let T:=N-Delta
    8≤Delta ∧ 4≤T ∧ 4*N*(D-1)<X*(T*Delta+N) := by
  dsimp
  have hD0 : 0<D := by linarith
  have hp0 : 0<p := by linarith
  have hP : 0≤2*p*(D-p) := mul_nonneg (by positivity) (by linarith)
  have hroot : √(p*D)<p+r := rho_sqrt hD0.le hp0 hr hc
  have hsupper : s<3*D/4 := by
    rcases hs with hs|hs
    · linarith
    · have hsq := Real.sq_sqrt (show 0≤2*p*(D-p)+1 by linarith)
      have hsqrt : √(2*p*(D-p)+1)≤3*D/4 := by
        apply nonneg_le_nonneg_of_sq_le_sq (by linarith : 0≤3*D/4)
        nlinarith [sq_nonneg (p-D/2),mul_nonneg (show 0≤D-1000 by linarith) hD0.le]
      linarith
  have hdelta : D/4≤max s (p+r-1) := by
    linarith [le_max_right s (p+r-1)]
  have hT : D/4≤D+p-2-max s (p+r-1) := by
    rcases le_total (p+r-1) s with h|h
    · rw [max_eq_left h]; linarith
    · rw [max_eq_right h]; linarith
  have hX : D/25≤2*D-2*s-p+r+2 := by
    rcases hs with hs|hs
    · have hrad : D/2≤√(p*D) := by
        apply nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
        have hsq := Real.sq_sqrt (mul_nonneg hp0.le hD0.le)
        nlinarith [mul_nonneg (sub_nonneg.mpr hp4.le) hD0.le]
      linarith
    · have hQ : 1≤√(2*p*(D-p)) := by
        apply nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
        have hsq := Real.sq_sqrt hP
        nlinarith [mul_nonneg hp0.le (show 0≤D-p-1 by linarith)]
      have hR : √(2*p*(D-p)+1)≤√(2*p*(D-p))+1/2 := by
        apply nonneg_le_nonneg_of_sq_le_sq (by linarith : 0≤√(2*p*(D-p))+1/2)
        nlinarith only [Real.sq_sqrt hP,Real.sq_sqrt (show 0≤2*p*(D-p)+1 by linarith),hQ]
      let x:=p/D
      have hx : 1/4≤x := (le_div_iff₀ hD0).2 (by linarith)
      have hx1 : x≤1 := (div_le_iff₀ hD0).2 (by linarith)
      have hxp : D*x=p := by dsimp [x]; field_simp
      have hA : √(p*D)=D*√x := by
        have hh : p*D=D^2*x := by linear_combination -D*hxp
        rw [hh,Real.sqrt_mul (sq_nonneg D),Real.sqrt_sq hD0.le]
      have hB : √(2*p*(D-p))=D*√(2*x*(1-x)) := by
        have hh : 2*p*(D-p)=D^2*(2*x*(1-x)) := by rw [←hxp]; ring
        rw [hh,Real.sqrt_mul (sq_nonneg D),Real.sqrt_sq hD0.le]
      have hF := mul_le_mul_of_nonneg_left (F_bound hx hx1) hD0.le
      have hF' : D/25≤2*D-2*p+√(p*D)-2*√(2*p*(D-p)) := by
        rw [hA,hB]; nlinarith only [hF,hxp]
      linarith
  exact ⟨by linarith,by linarith,cap_II hD hdelta hT hX (by ring)⟩
#print axioms regionII_bound
end HubLarge

namespace HubEndpointCheck
theorem large_real_bound {d p r : ℕ} (hd : 1000≤d+1) (hp : 2≤p) (hp' : p≤d)
    (hr : 1≤r) (hrs : r<sFor d p) (hc : p*(d+1-p)≤r*(2*p+r-1)) :
    let D:ℝ:=(d:ℝ)+1
    let s:ℝ:=sFor d p
    let N:=D+p-2
    let X:=2*D-2*s-p+r+2
    let Delta:=max s ((p:ℝ)+r-1)
    let T:=N-Delta
    8≤Delta ∧ 4≤T ∧ 4*N*(D-1)<X*(T*Delta+N) := by
  dsimp only
  let j:=d+1-p
  let q:=j/(2*p)
  let b:=strip p j
  let D:ℝ:=(d:ℝ)+1
  let s:ℝ:=sFor d p
  have hD : 1000≤D := by dsimp [D]; exact_mod_cast hd
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp
  have hpR0 : 0<(p:ℝ) := by linarith
  have hpu : (p:ℝ)≤D-1 := by
    have hh : (p:ℝ)≤(d:ℝ) := by exact_mod_cast hp'
    dsimp [D]; linarith
  have hrR : (1:ℝ)≤r := by exact_mod_cast hr
  have hrsR : (r:ℝ)≤s-1 := by
    have h : (r:ℝ)+1≤s := by dsimp [s]; exact_mod_cast (show r+1≤sFor d p by omega)
    linarith
  have hj : (j:ℝ)=D-p := by dsimp [j,D]; push_cast [Nat.cast_sub (show p≤d+1 by omega)]; ring
  have hcR : (p:ℝ)*(D-p)≤(r:ℝ)*(2*p+r-1) := by
    rw [←hj]
    have H : ((p*j:ℕ):ℝ)≤((r*(2*p+r-1):ℕ):ℝ) := by exact_mod_cast hc
    push_cast [Nat.cast_sub (show 1≤2*p+r by omega)] at H
    exact H
  change 8≤max s ((p:ℝ)+r-1) ∧ 4≤D+p-2-max s ((p:ℝ)+r-1) ∧
    4*(D+p-2)*(D-1)<(2*D-2*s-p+r+2)*((D+p-2-max s ((p:ℝ)+r-1))*max s ((p:ℝ)+r-1)+(D+p-2))
  by_cases H : 4*p≤d+1
  · have hp4 : (p:ℝ)≤D/4 := by
      have h : (4:ℝ)*p≤D := by dsimp [D]; exact_mod_cast H
      linarith
    have hq1 : 1≤q := (Nat.le_div_iff_mul_le (by omega : 0<2*p)).2 (by dsimp [j]; omega)
    have hq1R : (1:ℝ)≤q := by exact_mod_cast hq1
    have hqj : q≤j := Nat.div_le_self _ _
    have hqL : q*(2*p)≤j := Nat.div_mul_le_self _ _
    have hqU : j<(q+1)*(2*p) := by
      have hh := Nat.mod_add_div j (2*p)
      have hmod := Nat.mod_lt j (by omega : 0<2*p)
      change j%(2*p)+(2*p)*q=j at hh
      nlinarith only [hh,hmod]
    have hqLR : (q:ℝ)*(2*p)≤D-p := by rw [←hj]; exact_mod_cast hqL
    have hqUR : D-p<((q:ℝ)+1)*(2*p) := by rw [←hj]; exact_mod_cast hqU
    have hqlo := (le_div_iff₀ (show 0<2*(p:ℝ) by positivity)).2 hqLR
    have hqup := (div_lt_iff₀ (show 0<2*(p:ℝ) by positivity)).2 hqUR
    have hbB : (b:ℝ)≤(p:ℝ)/6+1 := by
      have h := strip_bound_nat p j
      change b≤p/6+1 at h
      have hbR : (b:ℝ)≤((p/6:ℕ):ℝ)+1 := by exact_mod_cast h
      have hq6 : (p/6)*6≤p := Nat.div_mul_le_self _ _
      have hq6R : ((p/6:ℕ):ℝ)*6≤p := by exact_mod_cast hq6
      linarith
    have hbp : 0<(b:ℝ) → D/5<(p:ℝ) ∧ (q:ℝ)=1 := by
      intro h
      have hbpos : 0<b := by exact_mod_cast h
      obtain ⟨_,_,hju,hqe⟩ := strip_pos_spec hbpos
      have hj4 : j<4*p := by omega
      have hj4R : D-p<4*(p:ℝ) := by rw [←hj]; exact_mod_cast hj4
      exact ⟨by linarith,by exact_mod_cast hqe⟩
    have hsR : s=D-p-(q:ℝ)+b := by
      have he := regionI_sFor hp hd H
      change sFor d p=j-q+b at he
      dsimp [s]
      rw [he,Nat.cast_add,Nat.cast_sub hqj,hj]
    exact HubLarge.regionI_bound hD hpR hp4 hrR hrsR hqlo hqup hq1R (by positivity) hbB hbp hsR hcR
  · have hp4 : D/4<(p:ℝ) := by
      have h : D<4*(p:ℝ) := by dsimp [D]; exact_mod_cast (lt_of_not_ge H)
      linarith
    have hsR := regionII_sFor hp hp' (lt_of_not_ge H)
    change s≤(j:ℝ)-1 ∨ s<Real.sqrt (2*(p:ℝ)*j+1) at hsR
    rw [hj] at hsR
    exact HubLarge.regionII_bound hD hpR hp4 hpu hrR hrsR hsR hcR
#print axioms large_real_bound

theorem large_good {d p r : ℕ} (hd : 1000≤d+1) (hp : 2≤p) (hp' : p≤d)
    (hr : 1≤r) (hrs : r<sFor d p) (hc : p*(d+1-p)≤r*(2*p+r-1)) :
    good d p (sFor d p) r=true := by
  let s:=sFor d p
  let N:=d+p-1
  let C:=max s (p+r-1)
  let T:=N-C
  let X:ℤ:=2*(d:ℤ)-2*s-p+r+4
  have H:=large_real_bound hd hp hp' hr hrs hc
  dsimp only at H
  have hN : (N:ℝ)=(d:ℝ)+p-1 := by dsimp [N]; push_cast [Nat.cast_sub (show 1≤d+p by omega)]; ring
  have hC : (C:ℝ)=max (s:ℝ) ((p:ℝ)+r-1) := by
    dsimp [C]
    rw [Nat.cast_max,Nat.cast_sub (show 1≤p+r by omega),Nat.cast_add,Nat.cast_one]
  have hX : (X:ℝ)=2*(d:ℝ)-2*s-p+r+4 := by dsimp [X]; push_cast; ring
  have h1 : (8:ℝ)≤C := by rw [hC]; exact H.1
  have h2 : (4:ℝ)≤(N:ℝ)-C := by rw [hN,hC]; linarith only [H.2.1]
  have hCN : C≤N := by
    have hh : (C:ℝ)≤N := by linarith
    exact_mod_cast hh
  have hT : (T:ℝ)=(N:ℝ)-C := Nat.cast_sub hCN
  have hreal : 4*(N:ℝ)*d<(X:ℝ)*((T:ℝ)*C+N) := by rw [hT,hN,hC,hX]; nlinarith only [H.2.2]
  have hh1 : 8≤C := by exact_mod_cast h1
  have hh2 : 4≤T := by
    have h : (4:ℝ)≤T := by rw [hT]; exact h2
    exact_mod_cast h
  have hh3 : 4*(N:ℤ)*d<X*((T:ℤ)*C+N) := by exact_mod_cast hreal
  unfold good
  change decide (4≤T ∧ 8≤C ∧ 4*(N:ℤ)*d<X*((T:ℤ)*C+N)) = true
  exact decide_eq_true ⟨hh2,hh1,hh3⟩
#print axioms large_good
end HubEndpointCheck

open GraphClassRows HubEndpointCheck
namespace HubIntegrated
theorem allHubNo {n d p m ρ : ℕ}
    (hd : 4≤d) (hp : 2≤p) (hp' : p≤d)
    (hpar : (d*p)%2=0) (hρ : 1≤ρ) (hmpos : 1≤m)
    (hS : m+ρ=sFor d p) (hcond : p*(d+1-p)≤ρ*(2*p+ρ-1))
    (hne : (d,p,m,ρ)≠(4,3,2,1))
    (A : Fin n→Fin n→Bool) (isD : Fin n→Bool)
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x)
    (hconn : ∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (he : (edgeSet A).card=d+p+ρ+m-2) (hn : d+p+ρ+m-2+2=n+m)
    (hD : ∑ x,indicator (isD x=true)=d)
    (hL : ∑ x,indicator (isD x=false)=p+ρ)
    (hDeg : ∀ x, if isD x then 2≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤m+ρ else
      1≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤p+ρ-1)
    (hNeed : ∀ x,isD x=true → d+p-1≤∑ v,indicator (A x v=true)*GraphClassRows.d A v) : False := by
  by_cases H : d≤999
  · exact finiteHubNo hd H hp hp' hpar hρ hmpos hS hcond hne A isD hl hs hconn he hn hD hL hDeg hNeed
  · have hg := large_good (show 1000≤d+1 by omega) hp hp' hρ (show ρ<sFor d p by omega) hcond
    rw [←hS] at hg
    exact good_no hg A isD hl hs he hn hD hL hDeg hNeed
#print axioms allHubNo
end HubIntegrated
