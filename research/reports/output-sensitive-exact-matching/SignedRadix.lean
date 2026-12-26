import Std
namespace SignedRadix

def pack (b : Nat) : List Int → Int
  | [] => 0
  | d::ds => d + (b:Int) * pack b ds

theorem packed_zero (b : Nat) (hb : 2 ≤ b) (D : List Int)
    (hsmall : ∀ d ∈ D, d.natAbs < b)
    (hz : pack b D = 0) : ∀ d ∈ D, d = 0 := by
  induction D with
  | nil => simp
  | cons d ds ih =>
    have hd : d.natAbs < b := hsmall d (by simp)
    have hdiv : (b:Int) ∣ d := by
      refine ⟨-(pack b ds),?_⟩
      simp [pack] at hz
      rw [Int.mul_neg]
      omega
    have hnat : b ∣ d.natAbs := by
      simpa using (Int.natAbs_dvd_natAbs.mpr hdiv)
    have hd0 : d = 0 := by
      by_cases he : d = 0
      · exact he
      · have hp : 0 < d.natAbs := by omega
        have := Nat.le_of_dvd hp hnat
        omega
    have hzmul : (b:Int) * pack b ds = 0 := by simpa [pack, hd0] using hz
    have hz' : pack b ds = 0 := by
      rcases Int.mul_eq_zero.mp hzmul with h | h
      · omega
      · exact h
    intro x hx
    simp at hx
    rcases hx with he | he
    · rw [he, hd0]
    · exact ih (fun y hy => hsmall y (by simp [hy])) hz' x he

theorem pack_sub (b : Nat) (A B : List Int) (h : A.length = B.length) :
    pack b (List.zipWith (· - ·) A B) = pack b A - pack b B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons a as => simp at h
  | cons a as ih =>
    cases B with
    | nil => simp at h
    | cons c cs =>
      have h' := Nat.succ.inj h
      simp only [List.zipWith_cons_cons, pack]
      rw [ih cs h']
      rw [Int.mul_sub]
      omega


theorem pack_add (b : Nat) (A B : List Int) (h : A.length = B.length) :
    pack b (List.zipWith (· + ·) A B) = pack b A + pack b B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons a as => simp at h
  | cons a as ih =>
    cases B with
    | nil => simp at h
    | cons c cs =>
      have h' := Nat.succ.inj h
      simp only [List.zipWith_cons_cons, pack]
      rw [ih cs h']
      rw [Int.mul_add]
      omega


theorem lift_bound (q h w : Nat) (hq : 0 < q) (hw : w < h*q) :
    w / q < h := by
  exact (Nat.div_lt_iff_lt_mul hq).mpr hw

theorem lift_injective (q u v : Nat)
    (hdiv : u/q = v/q) (hmod : u%q = v%q) : u = v := by
  have hu := Nat.mod_add_div u q
  have hv := Nat.mod_add_div v q
  rw [hdiv, hmod] at hu
  exact hu.symm.trans hv


theorem cycle_edge_gate (a b c l₁ l₂ r₁ r₂ : Nat)
    (ha : l₁ + l₂ + a = 1) (hb : a + b = 1)
    (hc : b + c = 1) (hd : c + r₁ + r₂ = 1) :
    (b = 0 ∧ l₁ + l₂ = 0 ∧ r₁ + r₂ = 0) ∨
    (b = 1 ∧ l₁ + l₂ = 1 ∧ r₁ + r₂ = 1) := by omega

theorem cycle_vertex_gate (v l r : Nat) (hl : v+l=1) (hr : v+r=1) :
    l+r=0 ∨ l+r=2 := by omega

#print axioms cycle_edge_gate
#print axioms cycle_vertex_gate
#print axioms lift_bound
#print axioms lift_injective
#print axioms pack_add
#print axioms packed_zero
#print axioms pack_sub
end SignedRadix
