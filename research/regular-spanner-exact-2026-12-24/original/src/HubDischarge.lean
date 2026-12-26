import GraphBase
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace HubDischarge
noncomputable section
open Finset
def c (T Δ : ℝ) := 4*T*Δ/(T*Δ+T+Δ)
def g (C k : ℝ) := if 4≤k then 1-C/k else 0
theorem c_bounds {T Δ : ℝ} (hT : 4≤T) (hD : 8≤Δ) : 1<c T Δ ∧ c T Δ<4 := by
  have hpos : 0<T*Δ+T+Δ := by positivity
  unfold c
  constructor
  · apply (lt_div_iff₀ hpos).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr hD)]
  · apply (div_lt_iff₀ hpos).2
    linarith
theorem c_balance {T Δ : ℝ} (hT : 4≤T) (hD : 8≤Δ) :
    (4-c T Δ)*T*Δ=c T Δ*(T+Δ) := by
  have hp : T*Δ+T+Δ ≠ 0 := by positivity
  unfold c
  field_simp
  ring
theorem g_nonneg {C k : ℝ} (hC : C≤4) : 0≤g C k := by
  unfold g
  split
  · rename_i hk
    have hp : 0<k := by linarith
    have hd : C/k≤1 := (div_le_iff₀ hp).2 (by linarith)
    linarith
  · rfl
theorem g_linear {C k Δ : ℝ} (hC : 3≤C) (h4 : C≤4)
    (hk : k≤Δ) (hD : 0<Δ) (hgap : k≤3 ∨ 4≤k) : (k-C)/Δ≤g C k := by
  unfold g
  split
  · rename_i h
    have hp : 0<k := by linarith
    have he : 1-C/k=(k-C)/k := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_left (by linarith) hp hk
  · have hk3 : k≤3 := hgap.resolve_right (by assumption)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le
theorem two_recip {T Δ a b : ℝ} (hT : 4≤T) (hD : 8≤Δ)
    (ha : a≤Δ) (hb : b≤Δ) (hab : T+Δ≤a+b) :
    1/a+1/b≤1/T+1/Δ := by
  have haT : T≤a := by linarith
  have hbT : T≤b := by linarith
  have ha0 : 0<a := by linarith
  have hb0 : 0<b := by linarith
  have ha' : 0<T+Δ-a := by linarith
  have hb' : T+Δ-a≤b := by linarith
  have hrec : 1/b≤1/(T+Δ-a) :=
    div_le_div_of_nonneg_left (by norm_num) ha' hb'
  have hprod : T*Δ≤a*(T+Δ-a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr haT) (sub_nonneg.mpr ha)]
  have he : 1/a+1/(T+Δ-a)=(T+Δ)/(a*(T+Δ-a)) := by
    field_simp
    ring
  have he' : 1/T+1/Δ=(T+Δ)/(T*Δ) := by
    field_simp
    ring
  calc
    _ ≤ 1/a+1/(T+Δ-a) := add_le_add_right hrec _
    _ = _ := he
    _ ≤ (T+Δ)/(T*Δ) := div_le_div_of_nonneg_left (by linarith) (by positivity) hprod
    _ = _ := he'.symm
theorem two_gain {T Δ a b : ℝ} (hT : 4≤T) (hD : 8≤Δ)
    (ha : a≤Δ) (hb : b≤Δ) (hab : T+Δ≤a+b) :
    c T Δ-2≤g (c T Δ) a+g (c T Δ) b := by
  have hc := c_bounds hT hD
  have hbal := c_balance hT hD
  have hrec := two_recip hT hD ha hb hab
  have ha4 : 4≤a := by linarith
  have hb4 : 4≤b := by linarith
  have hrel : c T Δ*(1/T+1/Δ)=4-c T Δ := by
    have hT0 : T≠0 := by linarith
    have hD0 : Δ≠0 := by linarith
    field_simp
    nlinarith [hbal]
  have hi := mul_le_mul_of_nonneg_left hrec (show 0≤c T Δ by linarith [hc.1])
  rw [hrel] at hi
  simp only [g,ha4,hb4,ite_true]
  have h1 : c T Δ*(1/a+1/b)=c T Δ/a+c T Δ/b := by ring
  rw [h1] at hi
  linarith
theorem three_linear {T Δ : ℝ} (hT : 4≤T) (hD : 8≤Δ) :
    c T Δ-3≤(T+Δ-3*c T Δ)/Δ := by
  have hc := c_bounds hT hD
  have hb := c_balance hT hD
  have hx : 0≤(T-c T Δ)^2+c T Δ*(Δ-c T Δ) := by
    apply add_nonneg (sq_nonneg _)
    apply mul_nonneg (by linarith [hc.1])
    linarith [hc.2]
  have hpos : 0<Δ := by linarith
  apply (le_div_iff₀ hpos).2
  have ht : 0<T := by linarith
  have hm : 0≤T*((T+Δ-3*c T Δ)-(c T Δ-3)*Δ) := by nlinarith only [hx,hb]
  have hh := nonneg_of_mul_nonneg_right hm ht
  linarith
#print axioms c_bounds
#print axioms c_balance
#print axioms g_nonneg
#print axioms g_linear
#print axioms two_recip
#print axioms two_gain
#print axioms three_linear

variable {V : Type*} [DecidableEq V]
theorem gain_low (S : Finset V) (deg : V→ℕ) {T Δ : ℝ} (hT : 4≤T) (hD : 8≤Δ)
    (hmax : ∀ x∈S,(deg x:ℝ)≤Δ) (hneed : T+Δ≤∑ x∈S,(deg x:ℝ))
    (hlo : S.card=2 ∨ S.card=3) :
    c T Δ-S.card≤∑ x∈S,g (c T Δ) (deg x) := by
  rcases hlo with h2|h3
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h2
    have ha := hmax a (by simp)
    have hb := hmax b (by simp)
    rw [h2]
    simp only [Nat.cast_ofNat]
    simpa [Finset.sum_insert,hab] using two_gain hT hD ha hb (by simpa [Finset.sum_insert,hab] using hneed)
  · rw [h3]
    simp only [Nat.cast_ofNat]
    have hc := c_bounds hT hD
    by_cases C : c T Δ≤3
    · exact le_trans (by linarith) (Finset.sum_nonneg fun _ _ => g_nonneg hc.2.le)
    · have H : ∀ x∈S,((deg x:ℝ)-c T Δ)/Δ≤g (c T Δ) (deg x) := by
        intro x hx
        apply g_linear (by linarith) hc.2.le (hmax x hx) (by linarith)
        by_cases h : deg x≤3
        · left; exact_mod_cast h
        · right; have : 4≤deg x := by omega
          exact_mod_cast this
      calc
        _ ≤ (T+Δ-3*c T Δ)/Δ := three_linear hT hD
        _ ≤ ((∑ x∈S,(deg x:ℝ))-3*c T Δ)/Δ := by apply (div_le_div_iff_of_pos_right (by linarith : 0<Δ)).2; linarith
        _ = ∑ x∈S,((deg x:ℝ)-c T Δ)/Δ := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, Finset.sum_sub_distrib]
          simp [h3]
        _ ≤ _ := Finset.sum_le_sum H
#print axioms gain_low

variable [Fintype V]
def neighbours (A : V→V→Bool) (x : V) : Finset V := univ.filter (fun y => A x y=true)
def degree (A : V→V→Bool) (x : V) : ℕ := (neighbours A x).card
def send (C : ℝ) (D : Bool) (k : ℕ) : ℝ :=
  if D then g C k else 1-1/(k:ℝ)
theorem send_lower {C : ℝ} (hC : 1≤C) (_h4 : C≤4) (D : Bool) (k : ℕ) (hk : 1≤k) :
    g C k≤send C D k := by
  cases D
  · simp only [send,Bool.false_eq_true,ite_false]
    unfold g
    split
    · have hp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
      have hh := div_le_div_of_nonneg_right hC hp.le
      linarith
    · have hp : 1≤(k:ℝ) := by exact_mod_cast hk
      have hh : 1/(k:ℝ)≤1 := (div_le_iff₀ (by linarith)).2 (by linarith)
      linarith
  · simp [send]
theorem send_nonneg {C : ℝ} (hC : 1≤C) (h4 : C≤4) (D : Bool) (k : ℕ) (hk : 1≤k) :
    0≤send C D k := le_trans (g_nonneg h4) (send_lower hC h4 D k hk)
theorem keep_L (C : ℝ) (k : ℕ) (hk : 1≤k) :
    (k:ℝ)-(k:ℝ)*send C false k=1 := by
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
  simp [send]
  field_simp
  ring
theorem keep_D_large (C : ℝ) (k : ℕ) (hk : 4≤k) :
    (k:ℝ)-(k:ℝ)*send C true k=C := by
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
  have h4 : 4≤(k:ℝ) := by exact_mod_cast hk
  simp [send,g,h4]
  field_simp
  ring
theorem local_charge (A : V→V→Bool) (D : V→Bool) {T Δ : ℝ}
    (hT : 4≤T) (hD : 8≤Δ) (hpos : ∀ x,1≤degree A x)
    (hmax : ∀ x,(degree A x:ℝ)≤Δ)
    (hmin : ∀ x,D x=true → 2≤degree A x)
    (hneed : ∀ x,D x=true → T+Δ≤∑ y∈neighbours A x,(degree A y:ℝ)) (x : V) :
    (if D x then c T Δ else 1) ≤
      (degree A x:ℝ)-(degree A x:ℝ)*send (c T Δ) (D x) (degree A x)
      +∑ y∈neighbours A x,send (c T Δ) (D y) (degree A y) := by
  have hc := c_bounds hT hD
  have hnon : 0≤∑ y∈neighbours A x,send (c T Δ) (D y) (degree A y) :=
    Finset.sum_nonneg fun y _ => send_nonneg hc.1.le hc.2.le _ _ (hpos y)
  by_cases hx : D x=true
  · simp only [hx,ite_true]
    by_cases hk : 4≤degree A x
    · rw [keep_D_large _ _ hk]
      linarith
    · have h2 := hmin x hx
      have hgap : (neighbours A x).card=2 ∨ (neighbours A x).card=3 := by
        change degree A x=2 ∨ degree A x=3
        omega
      have hgain := gain_low (neighbours A x) (degree A) hT hD (fun y _ => hmax y) (hneed x hx) hgap
      change c T Δ-(degree A x:ℝ)≤_ at hgain
      have hsmall : ¬4≤(degree A x:ℝ) := by exact_mod_cast hk
      have hz : send (c T Δ) true (degree A x)=0 := by simp [send,g,hsmall]
      rw [hz,mul_zero,sub_zero]
      have hsum : (∑ y∈neighbours A x,g (c T Δ) (degree A y))≤
          ∑ y∈neighbours A x,send (c T Δ) (D y) (degree A y) :=
        Finset.sum_le_sum fun y _ => send_lower hc.1.le hc.2.le _ _ (hpos y)
      linarith
  · have hf : D x=false := Bool.eq_false_of_not_eq_true hx
    simp only [hf,Bool.false_eq_true,ite_false]
    rw [keep_L _ _ (hpos x)]
    linarith
omit [DecidableEq V] in
theorem conserve (A : V→V→Bool) (hSymm : ∀ x y,A x y=A y x) (f : V→ℝ) :
    (∑ x, ∑ y∈neighbours A x,f y) = ∑ y,(degree A y:ℝ)*f y := by
  simp only [neighbours,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp_rw [hSymm _ y]
  rw [← Finset.sum_filter]
  simp [degree,neighbours,nsmul_eq_mul]
theorem discharge (A : V→V→Bool) (D : V→Bool) {T Δ : ℝ}
    (hT : 4≤T) (hD : 8≤Δ) (hSymm : ∀ x y,A x y=A y x)
    (hpos : ∀ x,1≤degree A x) (hmax : ∀ x,(degree A x:ℝ)≤Δ)
    (hmin : ∀ x,D x=true → 2≤degree A x)
    (hneed : ∀ x,D x=true → T+Δ≤∑ y∈neighbours A x,(degree A y:ℝ)) :
    (∑ x,if D x then c T Δ else 1)≤∑ x,(degree A x:ℝ) := by
  have hs := Finset.sum_le_sum (fun x (_ : x∈(univ : Finset V)) => local_charge A D hT hD hpos hmax hmin hneed x)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, conserve A hSymm] at hs
  linarith
#print axioms send_lower
#print axioms send_nonneg
#print axioms keep_L
#print axioms keep_D_large
#print axioms local_charge
#print axioms conserve
#print axioms discharge

theorem degree_eq {n : ℕ} (A : Fin n→Fin n→Bool) (x : Fin n) :
    degree A x=GraphClassRows.d A x := by
  unfold degree neighbours GraphClassRows.d GraphClassRows.indicator
  rw [← Finset.sum_filter]
  simp
theorem concrete {n T Δ : ℕ} (A : Fin n→Fin n→Bool) (D : Fin n→Bool)
    (hT : 4≤T) (hD : 8≤Δ) (hSymm : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hpos : ∀ x,1≤GraphClassRows.d A x)
    (hmax : ∀ x,GraphClassRows.d A x≤Δ)
    (hmin : ∀ x,D x=true → 2≤GraphClassRows.d A x)
    (hneed : ∀ x,D x=true → T+Δ≤∑ y,GraphClassRows.indicator (A x y=true)*GraphClassRows.d A y) :
    c (T:ℝ) Δ*(∑ x, (GraphClassRows.indicator (D x=true):ℝ))+
      (∑ x, (GraphClassRows.indicator (D x=false):ℝ))≤
      2*((GraphClassRows.edgeSet A).card:ℝ) := by
  have hd : ∀ x, (degree A x:ℝ)≤(Δ:ℝ) := by
    intro x
    rw [degree_eq]
    exact_mod_cast hmax x
  have hn : ∀ x,D x=true → (T:ℝ)+Δ≤∑ y∈neighbours A x,(degree A y:ℝ) := by
    intro x hx
    have hr : (∑ y∈neighbours A x,(degree A y:ℝ))=
        ((∑ y,GraphClassRows.indicator (A x y=true)*GraphClassRows.d A y : ℕ):ℝ) := by
      simp only [neighbours,Finset.sum_filter,Nat.cast_sum,Nat.cast_mul,degree_eq]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : A x y=true <;> simp [h,GraphClassRows.indicator]
    rw [hr]
    exact_mod_cast hneed x hx
  have h := discharge A D (show (4:ℝ)≤T by exact_mod_cast hT)
    (show (8:ℝ)≤Δ by exact_mod_cast hD) hSymm
    (fun x => by rw [degree_eq]; exact hpos x) hd
    (fun x hx => by rw [degree_eq]; exact hmin x hx) hn
  have hleft : (∑ x,if D x then c (T:ℝ) Δ else (1:ℝ))=
      c (T:ℝ) Δ*(∑ x, (GraphClassRows.indicator (D x=true):ℝ))+
      (∑ x, (GraphClassRows.indicator (D x=false):ℝ)) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases D x <;> simp [GraphClassRows.indicator]
  have hr : (∑ x,(degree A x:ℝ))=2*((GraphClassRows.edgeSet A).card:ℝ) := by
    simp_rw [degree_eq]
    exact_mod_cast GraphClassRows.degreeSumEdges A hSymm hl
  rw [hleft,hr] at h
  exact h
theorem hub_arith {T Δ d L m p ρ s e : ℝ} (hT : 4≤T) (hD : 8≤Δ)
    (he : e=d+L+m-2) (hL : L≤p+ρ) (hm : m≤s-ρ)
    (hcharge : c T Δ*d+L≤2*e) :
    (2*d-2*s-p+ρ+4)*(T*Δ+T+Δ)≤4*(T+Δ)*d := by
  have hp : 0<T*Δ+T+Δ := by positivity
  have hX : 2*d-2*s-p+ρ+4≤(4-c T Δ)*d := by nlinarith
  have hrel : (4-c T Δ)*(T*Δ+T+Δ)=4*(T+Δ) := by
    have hb := c_balance hT hD
    nlinarith only [hb]
  have hh := mul_le_mul_of_nonneg_right hX hp.le
  calc
    _ ≤ ((4-c T Δ)*d)*(T*Δ+T+Δ) := hh
    _ = ((4-c T Δ)*(T*Δ+T+Δ))*d := by ring
    _ = _ := by rw [hrel]
#print axioms degree_eq
#print axioms concrete
#print axioms hub_arith

theorem hub_no_graph {n T Δ d L m p ρ s : ℕ} (A : Fin n→Fin n→Bool) (D : Fin n→Bool)
    (hT : 4≤T) (hD : 8≤Δ) (hSymm : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hpos : ∀ x,1≤GraphClassRows.d A x) (hmax : ∀ x,GraphClassRows.d A x≤Δ)
    (hmin : ∀ x,D x=true → 2≤GraphClassRows.d A x)
    (hneed : ∀ x,D x=true → T+Δ≤∑ y,GraphClassRows.indicator (A x y=true)*GraphClassRows.d A y)
    (hCountD : (∑ x, GraphClassRows.indicator (D x=true))=d)
    (hCountL : (∑ x, GraphClassRows.indicator (D x=false))=L)
    (he : (GraphClassRows.edgeSet A).card+2=d+L+m)
    (hL : L≤p+ρ) (hm : m+ρ≤s)
    (hstrict : 4*((T:ℝ)+Δ)*d < (2*(d:ℝ)-2*s-p+ρ+4)*((T:ℝ)*Δ+T+Δ)) : False := by
  have hc := concrete A D hT hD hSymm hl hpos hmax hmin hneed
  have hdR : (∑ x,(GraphClassRows.indicator (D x=true):ℝ))=(d:ℝ) := by exact_mod_cast hCountD
  have hLR : (∑ x,(GraphClassRows.indicator (D x=false):ℝ))=(L:ℝ) := by exact_mod_cast hCountL
  rw [hdR,hLR] at hc
  have heR : ((GraphClassRows.edgeSet A).card:ℝ)+2=(d:ℝ)+L+m := by exact_mod_cast he
  have hmR : (m:ℝ)+ρ≤s := by exact_mod_cast hm
  have h := hub_arith (show (4:ℝ)≤T by exact_mod_cast hT) (show (8:ℝ)≤Δ by exact_mod_cast hD)
    (show ((GraphClassRows.edgeSet A).card:ℝ)=(d:ℝ)+L+m-2 by linarith)
    (show (L:ℝ)≤p+ρ by exact_mod_cast hL)
    (show (m:ℝ)≤s-ρ by linarith) hc
  exact (not_lt_of_ge h) hstrict
#print axioms hub_no_graph
end
end HubDischarge
