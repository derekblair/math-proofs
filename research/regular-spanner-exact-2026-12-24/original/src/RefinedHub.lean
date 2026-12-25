import HubDischarge
open Finset GraphClassRows
namespace RefinedHub
open HubDischarge
noncomputable section
def send2 (c lam : ℝ) (D : Bool) (k : ℕ) : ℝ :=
  if D then g c k else 1-lam/(k:ℝ)
theorem send2_nonneg {c lam : ℝ} (hc : c≤4) (hlam : lam≤1) (D : Bool) (k : ℕ) (hk : 1≤k) :
    0≤send2 c lam D k := by
  cases D
  · have hp : 0<(k:ℝ) := by exact_mod_cast hk
    have h1 : (1:ℝ)≤k := by exact_mod_cast hk
    have hh : lam/(k:ℝ)≤1 := (div_le_iff₀ hp).2 (by linarith)
    simp [send2]
    linarith
  · simpa [send2] using (g_nonneg (k := (k:ℝ)) hc)
theorem keep_L2 (c lam : ℝ) (k : ℕ) (hk : 1≤k) :
    (k:ℝ)-(k:ℝ)*send2 c lam false k=lam := by
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
  simp [send2]
  field_simp
  ring
theorem keep_D2 (c lam : ℝ) (k : ℕ) (hk : 4≤k) :
    (k:ℝ)-(k:ℝ)*send2 c lam true k=c := by
  exact keep_D_large c k hk
variable {V : Type*} [DecidableEq V]
theorem low_gain (S : Finset V) (deg : V→ℕ) (F : ℕ→ℝ) (c : ℝ) (N M : ℕ)
    (hmax : ∀ x∈S,1≤deg x ∧ deg x≤M)
    (hneed : N≤∑ x∈S,deg x) (hlo : S.card=2 ∨ S.card=3)
    (h2 : ∀ a b,1≤a → a≤M → 1≤b → b≤M → N≤a+b → c-2≤F a+F b)
    (h3 : ∀ a b e,1≤a → a≤M → 1≤b → b≤M → 1≤e → e≤M → N≤a+b+e → c-3≤F a+F b+F e) :
    c-S.card≤∑ x∈S,F (deg x) := by
  rcases hlo with H|H
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp H
    have ha := hmax a (by simp)
    have hb := hmax b (by simp)
    rw [H]
    simpa [Finset.sum_insert,hab] using h2 (deg a) (deg b) ha.1 ha.2 hb.1 hb.2 (by simpa [Finset.sum_insert,hab] using hneed)
  · obtain ⟨a,b,e,hab,hae,hbe,rfl⟩ := Finset.card_eq_three.mp H
    have ha := hmax a (by simp)
    have hb := hmax b (by simp)
    have he := hmax e (by simp)
    rw [H]
    simpa [Finset.sum_insert,hab,hae,hbe,add_assoc] using h3 (deg a) (deg b) (deg e) ha.1 ha.2 hb.1 hb.2 he.1 he.2
      (by simpa [Finset.sum_insert,hab,hae,hbe,add_assoc] using hneed)
variable [Fintype V]
theorem discharge2 (A : V→V→Bool) (D : V→Bool) (c lam : ℝ) (N M : ℕ) (F : ℕ→ℝ)
    (hc : c≤4) (hlam : lam≤1) (hs : ∀ x y,A x y=A y x)
    (hpos : ∀ x,1≤degree A x) (hmax : ∀ x,degree A x≤M)
    (hmin : ∀ x,D x=true → 2≤degree A x)
    (hneed : ∀ x,D x=true → N≤∑ y∈neighbours A x,degree A y)
    (hfloor : ∀ x,F (degree A x)≤send2 c lam (D x) (degree A x))
    (h2 : ∀ a b,1≤a → a≤M → 1≤b → b≤M → N≤a+b → c-2≤F a+F b)
    (h3 : ∀ a b e,1≤a → a≤M → 1≤b → b≤M → 1≤e → e≤M → N≤a+b+e → c-3≤F a+F b+F e) :
    (∑ x,if D x then c else lam)≤∑ x,(degree A x:ℝ) := by
  have localBound : ∀ x,(if D x then c else lam)≤
      (degree A x:ℝ)-(degree A x:ℝ)*send2 c lam (D x) (degree A x)+
      ∑ y∈neighbours A x,send2 c lam (D y) (degree A y) := by
    intro x
    have hn : 0≤∑ y∈neighbours A x,send2 c lam (D y) (degree A y) :=
      Finset.sum_nonneg fun y _ => send2_nonneg hc hlam _ _ (hpos y)
    by_cases hx : D x=true
    · simp only [hx,ite_true]
      by_cases hk : 4≤degree A x
      · rw [keep_D2 _ _ _ hk]
        linarith
      · have hmin' := hmin x hx
        have hgap : (neighbours A x).card=2 ∨ (neighbours A x).card=3 := by
          change degree A x=2 ∨ degree A x=3
          omega
        have hgain := low_gain (neighbours A x) (degree A) F c N M
          (fun y _ => ⟨hpos y,hmax y⟩) (hneed x hx) hgap h2 h3
        change c-(degree A x:ℝ)≤_ at hgain
        have hz : send2 c lam true (degree A x)=0 := by
          have hk' : ¬4≤(degree A x:ℝ) := by exact_mod_cast hk
          simp [send2,g,hk']
        rw [hz,mul_zero,sub_zero]
        have hsum : (∑ y∈neighbours A x,F (degree A y))≤∑ y∈neighbours A x,send2 c lam (D y) (degree A y) :=
          Finset.sum_le_sum fun y _ => hfloor y
        linarith
    · have hf : D x=false := Bool.eq_false_of_not_eq_true hx
      simp only [hf,Bool.false_eq_true,ite_false]
      rw [keep_L2 _ _ _ (hpos x)]
      linarith
  have hsum := Finset.sum_le_sum (fun x (_ : x∈(univ : Finset V)) => localBound x)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,HubDischarge.conserve A hs] at hsum
  linarith
#print axioms send2_nonneg
#print axioms keep_L2
#print axioms keep_D2
#print axioms low_gain
#print axioms discharge2
end
end RefinedHub
