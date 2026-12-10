import Std
namespace ModularWitness

theorem coprime_product (p : Nat) (L : List Nat)
    (h : ∀ x ∈ L, p.Coprime x) : p.Coprime L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons]
    exact (h x (by simp)).mul_right (ih (fun y hy => h y (by simp [hy])))

theorem product_dvd (L : List Nat) (d : Nat)
    (hc : L.Pairwise Nat.Coprime) (hd : ∀ x ∈ L, x ∣ d) :
    L.prod ∣ d := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    have h := List.pairwise_cons.mp hc
    simp only [List.prod_cons]
    exact (coprime_product p ps h.1).mul_dvd_of_dvd_of_dvd
      (hd p (by simp)) (ih h.2 (fun x hx => hd x (by simp [hx])))

theorem pow_length_le_product (L : List Nat) (h : ∀ x ∈ L, 2 ≤ x) :
    2 ^ L.length ≤ L.prod := by
  induction L with
  | nil => decide
  | cons p ps ih =>
    simp only [List.length_cons, Nat.pow_succ, List.prod_cons]
    rw [Nat.mul_comm (2 ^ ps.length) 2]
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun x hx => h x (by simp [hx])))

def collision (p d : Nat) : Bool := decide (p ∣ d)

theorem collision_count (P : List Nat) (d B : Nat)
    (hp : P.Pairwise Nat.Coprime) (h2 : ∀ p ∈ P, 2 ≤ p)
    (hd0 : 0 < d) (hd : d < 2^(B+1)) :
    (P.filter (fun p => collision p d)).length ≤ B := by
  let L := P.filter (fun p => collision p d)
  have hpair : L.Pairwise Nat.Coprime := hp.filter _
  have hmin : ∀ p ∈ L, 2 ≤ p := fun p h => h2 p (List.mem_filter.mp h).1
  have hdiv : ∀ p ∈ L, p ∣ d := by
    intro p h
    have := (List.mem_filter.mp h).2
    simpa [collision] using this
  have hprod := Nat.le_of_dvd hd0 (product_dvd L d hpair hdiv)
  have hpow := pow_length_le_product L hmin
  have hlt : 2 ^ L.length < 2 ^ (B+1) := Nat.lt_of_le_of_lt (Nat.le_trans hpow hprod) hd
  have := (Nat.pow_lt_pow_iff_right (by decide : (1:Nat)<2)).mp hlt
  change L.length ≤ B
  omega

theorem filter_or_bound {α : Type} (P : List α) (f g : α → Bool) :
    (P.filter (fun p => f p || g p)).length ≤
      (P.filter f).length + (P.filter g).length := by
  induction P with
  | nil => simp
  | cons p ps ih =>
    cases hf : f p <;> cases hg : g p <;>
      simp [hf, hg] at * <;> omega

def covers (D : List Nat) (p : Nat) : Bool :=
  D.any (fun d => collision p d)

theorem covered_bound (P D : List Nat) (B : Nat)
    (hp : P.Pairwise Nat.Coprime) (h2 : ∀ p ∈ P, 2 ≤ p)
    (hd : ∀ d ∈ D, 0 < d ∧ d < 2^(B+1)) :
    (P.filter (covers D)).length ≤ D.length * B := by
  induction D with
  | nil => simp [covers]
  | cons d ds ih =>
    have h := filter_or_bound P (fun p => collision p d) (covers ds)
    have hc := collision_count P d B hp h2 (hd d (by simp)).1 (hd d (by simp)).2
    have hi := ih (fun x hx => hd x (by simp [hx]))
    change (P.filter (fun p => collision p d || covers ds p)).length ≤ (d::ds).length * B
    simp only [List.length_cons, Nat.add_mul]
    omega

theorem fresh_modulus (P D : List Nat) (B : Nat)
    (hp : P.Pairwise Nat.Coprime) (h2 : ∀ p ∈ P, 2 ≤ p)
    (hd : ∀ d ∈ D, 0 < d ∧ d < 2^(B+1))
    (hl : D.length * B < P.length) :
    ∃ p ∈ P, covers D p = false := by
  classical
  by_cases h : ∃ p ∈ P, covers D p = false
  · exact h
  have hall : ∀ p ∈ P, covers D p = true := by
    intro p hm
    cases he : covers D p
    · exact False.elim (h ⟨p,hm,he⟩)
    · rfl
  have he := List.filter_eq_self.mpr hall
  have hb := covered_bound P D B hp h2 hd
  rw [he] at hb
  omega

theorem congruent_iff_divides (p : Nat) (w t : Int) :
    w % (p : Int) = t % (p : Int) ↔ p ∣ (w-t).natAbs := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  simpa using (Int.natAbs_dvd_natAbs (a := (p:Int)) (b := w-t)).symm

theorem new_value (known : List Int) (p : Nat) (w t : Int)
    (he : w % (p:Int) = t % (p:Int))
    (hf : ∀ x ∈ known, ¬p ∣ (x-t).natAbs) :
    w ∉ known := by
  intro hm
  exact hf w hm ((congruent_iff_divides p w t).mp he)

theorem any_exact_implies_modular (weights : List Int) (t : Int) (p : Nat)
    (h : t ∈ weights) : ∃ w ∈ weights, w % (p:Int) = t % (p:Int) :=
  ⟨t,h,rfl⟩


theorem unknown_separation (P : List Nat) (S : List Int) (w : Int) (B : Nat)
    (hp : P.Pairwise Nat.Coprime) (h2 : ∀ p ∈ P, 2 ≤ p)
    (hw : w ∉ S)
    (hB : ∀ x ∈ S, (w-x).natAbs < 2^(B+1))
    (hl : S.length * B < P.length) :
    ∃ p ∈ P, ∀ x ∈ S, w % (p:Int) ≠ x % (p:Int) := by
  let D := S.map (fun x => (w-x).natAbs)
  have hd : ∀ d ∈ D, 0 < d ∧ d < 2^(B+1) := by
    intro d h
    obtain ⟨x,hx,he⟩ := List.mem_map.mp h
    rw [← he]
    constructor
    · have hne : w ≠ x := by intro heq; exact hw (heq ▸ hx)
      omega
    · exact hB x hx
  have hlen : D.length * B < P.length := by simpa [D] using hl
  obtain ⟨p,hp',hc⟩ := fresh_modulus P D B hp h2 hd hlen
  refine ⟨p,hp',?_⟩
  intro x hx he
  have hdiv := (congruent_iff_divides p w x).mp he
  have hm : (w-x).natAbs ∈ D := List.mem_map.mpr ⟨x,hx,rfl⟩
  have hc' : covers D p = true := List.any_eq_true.mpr ⟨(w-x).natAbs,hm,by simp [collision,hdiv]⟩
  rw [hc] at hc'
  contradiction

theorem enumeration_complete (P : List Nat) (S W : List Int) (B : Nat)
    (hp : P.Pairwise Nat.Coprime) (h2 : ∀ p ∈ P, 2 ≤ p)
    (hB : ∀ w ∈ W, ∀ x ∈ S, (w-x).natAbs < 2^(B+1))
    (hl : S.length * B < P.length)
    (hno : ∀ p ∈ P, ∀ w ∈ W, ∃ x ∈ S, w % (p:Int) = x % (p:Int)) :
    ∀ w ∈ W, w ∈ S := by
  intro w hw
  by_cases hs : w ∈ S
  · exact hs
  · obtain ⟨p,hp',hne⟩ := unknown_separation P S w B hp h2 hs (hB w hw) hl
    obtain ⟨x,hx,he⟩ := hno p hp' w hw
    exact False.elim (hne x hx he)

#print axioms unknown_separation
#print axioms enumeration_complete
#print axioms product_dvd
#print axioms collision_count
#print axioms fresh_modulus
#print axioms new_value
end ModularWitness
