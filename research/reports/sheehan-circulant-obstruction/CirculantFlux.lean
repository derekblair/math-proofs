import Mathlib

namespace CirculantFlux

def flux (a c : ℤ → ℤ) (i : ℤ) :=
  a i+c i+c (i+1)+c (i+2)+c (i+3)

/-- Local degree balance conserves the integer cut flux. -/
theorem flux_step (a b c : ℤ → ℤ) (i : ℤ)
    (hout : ∀ j, a j+b j+c j=1)
    (hin : ∀ j, a (j-1)+b (j-2)+c (j+2)=1) :
    flux a c i = flux a c (i-1) := by
  have h := hin (i+1)
  have e1 : i+1-1=i := by omega
  have e2 : i+1-2=i-1 := by omega
  have e3 : i+1+2=i+3 := by omega
  rw [e1,e2,e3] at h
  have h0 : i-1+1=i := by omega
  have h1 : i-1+2=i+1 := by omega
  have h2 : i-1+3=i+2 := by omega
  simp only [flux,h0,h1,h2]
  have ho := hout (i-1)
  omega

/-- If K is one, every step is +1. A -2 step would force its
two-steps-earlier vertex to take +2, a forbidden local two-cycle. -/
theorem flux_one_no_negative (a b c : ℤ → ℤ) (i : ℤ)
    (bounds : ∀ j, 0≤a j ∧ 0≤b j ∧ 0≤c j)
    (hout : ∀ j, a j+b j+c j=1)
    (hflux : ∀ j, flux a c j=1)
    (noTwo : ∀ j, b j+c (j+2)≤1) :
    c i=0 := by
  have hi := (bounds i).2.2
  have ho := hout i
  have ha := (bounds i).1
  have hb := (bounds i).2.1
  have hm := hflux (i-2)
  have h1 : i-2+1=i-1 := by omega
  have h2 : i-2+2=i := by omega
  have h3 : i-2+3=i+1 := by omega
  simp only [flux,h1,h2,h3] at hm
  have hv := bounds (i-2)
  have hleft := (bounds (i-1)).2.2
  have hright := (bounds (i+1)).2.2
  have hw := hout (i-2)
  have ht := noTwo (i-2)
  rw [h2] at ht
  omega

/-- If K is three, every step is +1 or -2. A +2 step forces
the matching -2 step at its target, also a forbidden two-cycle. -/
theorem flux_three_no_positive_two (a b c : ℤ → ℤ) (i : ℤ)
    (bounds : ∀ j, 0≤a j ∧ 0≤b j ∧ 0≤c j)
    (hout : ∀ j, a j+b j+c j=1)
    (hflux : ∀ j, flux a c j=3)
    (noTwo : ∀ j, b j+c (j+2)≤1) :
    b i=0 := by
  have h := hflux i
  unfold flux at h
  have p := hout i
  have p1 := hout (i+1)
  have p2 := hout (i+2)
  have p3 := hout (i+3)
  obtain ⟨a0,b0,c0⟩ := bounds i
  obtain ⟨a1,b1,c1⟩ := bounds (i+1)
  obtain ⟨a2,b2,c2⟩ := bounds (i+2)
  obtain ⟨a3,b3,c3⟩ := bounds (i+3)
  have h2 := noTwo i
  omega

theorem flux_three_periodic (a b c : ℤ → ℤ) (i : ℤ)
    (hout : ∀ j, a j+b j+c j=1)
    (hnob : ∀ j, b j=0)
    (hflux : ∀ j, flux a c j=3) :
    a (i+1)+a (i+2)+a (i+3)=1 ∧ a (i+4)=a (i+1) := by
  have he : ∀ j, c j=1-a j := by intro j; have h:=hout j; rw [hnob] at h; omega
  have hg : ∀ j, a (j+1)+a (j+2)+a (j+3)=1 := by
    intro j; have h:=hflux j; simp only [flux,he] at h; omega
  refine ⟨hg i,?_⟩
  have g0:=hg i
  have g1:=hg (i+1)
  have e1 : i+1+1=i+2 := by omega
  have e2 : i+1+2=i+3 := by omega
  have e3 : i+1+3=i+4 := by omega
  rw [e1,e2,e3] at g1
  omega

/-- A line-lift chain either closes at its current upper end or grows by
one odd step and one even backward step. This is the local induction
used to give a contractible orbit odd size. -/
theorem line_extend (f : ℤ → ℤ) (x : ℤ)
    (stepx : f x=x+1 ∨ f x=x+2 ∨ f x=x-2)
    (notBack : f x ≠ x-2) (earlierEven : f (x-1) ≠ x+1)
    (predecessor : ∃ y, f y=x+1 ∧ (f y=y+1 ∨ f y=y+2 ∨ f y=y-2)) :
    f x=x+1 ∨ (f x=x+2 ∧ f (x+3)=x+1) := by
  rcases stepx with hx|hx|hx
  · exact Or.inl hx
  · right
    refine ⟨hx,?_⟩
    obtain ⟨y,hy,hs⟩ := predecessor
    rcases hs with h|h|h
    · have e : y=x := by omega
      rw [e,hx] at hy
      omega
    · have e : y=x-1 := by omega
      rw [e] at hy
      exact False.elim (earlierEven hy)
    · have e : y=x+3 := by omega
      rwa [e] at hy
  · exact False.elim (notBack hx)

#print axioms line_extend
#print axioms flux_step
#print axioms flux_one_no_negative
#print axioms flux_three_no_positive_two
#print axioms flux_three_periodic
end CirculantFlux
