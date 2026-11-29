import Std

namespace MonoGrowth

abbrev Point (n : Nat) := BitVec n × BitVec n

def tau {n : Nat} (x : Point n) : Point n := (x.1, x.2 ^^^ x.1)
def sigma {n : Nat} (e : BitVec n) (x : Point n) : Point n :=
  (x.1 ^^^ x.2 ^^^ e, x.2)
def graft {n : Nat} (e : BitVec n) (x : Point n) : Point n :=
  (x.2 ^^^ e, x.1 ^^^ e)

theorem graft_factor {n : Nat} (e : BitVec n) (x : Point n) :
    graft e x = tau (sigma e (tau x)) := by
  rcases x with ⟨p,v⟩
  simp only [graft, tau, sigma, Prod.mk.injEq]
  have a : p ^^^ (v ^^^ p) ^^^ e = v ^^^ e := by
    calc
      _ = (p ^^^ p) ^^^ v ^^^ e := by ac_rfl
      _ = _ := by simp
  rw [a]
  refine ⟨rfl,?_⟩
  symm
  calc
    _ = p ^^^ (v ^^^ v) ^^^ e := by ac_rfl
    _ = _ := by simp

theorem two_sigmas {n : Nat} (e f : BitVec n) (x : Point n) :
    sigma e (sigma f x) = (x.1 ^^^ (e ^^^ f), x.2) := by
  rcases x with ⟨p,v⟩
  simp only [sigma, Prod.mk.injEq, and_true]
  calc
    _ = p ^^^ (v ^^^ v) ^^^ (e ^^^ f) := by ac_rfl
    _ = _ := by simp

theorem tau_translate {n : Nat} (d : BitVec n) (x : Point n) :
    tau ((tau x).1 ^^^ d, (tau x).2) = (x.1 ^^^ d, x.2 ^^^ d) := by
  rcases x with ⟨p,v⟩
  simp only [tau, Prod.mk.injEq, true_and]
  calc
    _ = v ^^^ (p ^^^ p) ^^^ d := by ac_rfl
    _ = _ := by simp

def Stable {n : Nat} (P : Point n → Prop) (map : Point n → Point n) :=
  ∀ x, P x → P (map x)

theorem unchanged_graft {n : Nat} (P : Point n → Prop) (e : BitVec n)
    (hτ : Stable P tau) (hσ : Stable P (sigma e)) :
    Stable P (graft e) := by
  intro x hx
  rw [graft_factor]
  exact hτ _ (hσ _ (hτ _ hx))

/-- Two distinct singleton labels that support zero-growth grafts force both
horizontal and diagonal translation by their difference. -/
theorem forces_translations {n : Nat} (P : Point n → Prop) (e f : BitVec n)
    (hτ : Stable P tau) (he : Stable P (sigma e)) (hf : Stable P (sigma f)) :
    Stable P (fun x => (x.1 ^^^ (e ^^^ f), x.2)) ∧
    Stable P (fun x => (x.1 ^^^ (e ^^^ f), x.2 ^^^ (e ^^^ f))) := by
  have hh : Stable P (fun x => (x.1 ^^^ (e ^^^ f), x.2)) := by
    intro x hx
    change P (x.1 ^^^ (e ^^^ f), x.2)
    rw [←two_sigmas e f x]
    exact he _ (hf _ hx)
  refine ⟨hh,?_⟩
  intro x hx
  change P (x.1 ^^^ (e ^^^ f), x.2 ^^^ (e ^^^ f))
  rw [←tau_translate (e ^^^ f) x]
  exact hτ _ (hh _ (hτ _ hx))

theorem graft_conjugation {n : Nat} (e : BitVec n) (x : Point n) :
    graft e (tau (graft e x)) = sigma e x := by
  rcases x with ⟨p,v⟩
  change ((p ^^^ e) ^^^ (v ^^^ e) ^^^ e, (v ^^^ e) ^^^ e) =
    (p ^^^ v ^^^ e, v)
  simp only [Prod.mk.injEq]
  constructor
  · calc
      _ = (p ^^^ v ^^^ e) ^^^ (e ^^^ e) := by ac_rfl
      _ = _ := by simp
  · calc
      _ = v ^^^ (e ^^^ e) := by ac_rfl
      _ = _ := by simp

theorem all_pair_translations {n : Nat} (P : Point n → Prop) (d : BitVec n)
    (hτ : Stable P tau)
    (hD : Stable P (fun x => (x.1 ^^^ d, x.2 ^^^ d))) :
    Stable P (fun x => (x.1 ^^^ d, x.2)) ∧
    Stable P (fun x => (x.1, x.2 ^^^ d)) := by
  have hh : Stable P (fun x => (x.1 ^^^ d, x.2)) := by
    intro x hx
    have h := hτ _ (hD _ (hτ _ hx))
    have eq : tau (((tau x).1 ^^^ d), ((tau x).2 ^^^ d)) =
        (x.1 ^^^ d, x.2) := by
      rcases x with ⟨p,v⟩
      simp only [tau, Prod.mk.injEq, true_and]
      calc
        _ = v ^^^ (p ^^^ p) ^^^ (d ^^^ d) := by ac_rfl
        _ = _ := by simp
    change P (x.1 ^^^ d, x.2)
    rw [←eq]
    exact h
  refine ⟨hh,?_⟩
  intro x hx
  have h := hh _ (hD _ hx)
  have eq : ((x.1 ^^^ d) ^^^ d, x.2 ^^^ d) = (x.1, x.2 ^^^ d) := by
    simp [BitVec.xor_assoc]
  change P (x.1, x.2 ^^^ d)
  rw [←eq]
  exact h

/-- Exact pair updates for grafting a singleton on coordinate side zero. -/
def caps (c₀ c₁ : Nat) : Nat × Nat :=
  (min 4 (min c₀ (2+c₁)), min 4 (min (1+c₁) (1+c₀)))

theorem cut_run_saturates (c₀ c₁ : Nat)
    (h₀ : c₀ ≤ 4) (h₁ : c₁ ≤ 4) (h₂ : c₀ ≤ c₁+1) (h₃ : c₁ ≤ c₀+1) :
    let a := caps c₀ c₁
    let b := caps a.1 a.2
    caps b.1 b.2 = b := by
  simp only [caps, Prod.mk.injEq]
  omega

end MonoGrowth

#print axioms MonoGrowth.unchanged_graft
#print axioms MonoGrowth.forces_translations
#print axioms MonoGrowth.cut_run_saturates
#print axioms MonoGrowth.graft_conjugation
#print axioms MonoGrowth.all_pair_translations
