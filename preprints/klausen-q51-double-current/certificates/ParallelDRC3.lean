import Mathlib
namespace ParallelDRC
noncomputable section

def Z (a b : ℝ) : ℝ := 1+3*a^2+3*a*b+a^3*b

def N (a b : ℝ) : ℝ := 1+2*a^2+6*a*b+3*a^2*b^2

def bad (a b : ℝ) : ℝ := (1-a^2)^2*N a b/(Z a b)^2

def bracket (a b : ℝ) : ℝ := 2*a*(1+3*a^2)-b*(3+6*a^2-a^4)

theorem closed_event_inclusion (a b : ℝ) :
    3*(1-a^2)^2*(1+a*b)^2-2*(1-a^2)^3 =
      (1-a^2)^2*N a b := by unfold N; ring

theorem numerator_factor (a b : ℝ) :
    N a b*(Z a 0)^2-N a 0*(Z a b)^2 =
      2*a^2*b*(1-a^2)*bracket a b := by
  unfold N Z bracket
  ring

theorem partition_pos (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    0<Z a b := by
  unfold Z
  positivity

theorem bad_increase (a b : ℝ) (ha : 0<a) (ha1 : a<1)
    (hb : 0<b) (hc : 0<bracket a b) : bad a 0<bad a b := by
  have hq : 0<1-a^2 := by nlinarith [sq_nonneg a,mul_pos ha (sub_pos.mpr ha1)]
  have h := numerator_factor a b
  have hh : 0<2*a^2*b*(1-a^2)*bracket a b := by positivity
  have hpos : 0<N a b*(Z a 0)^2-N a 0*(Z a b)^2 := by rw [h]; exact hh
  have hD0 : 0<(Z a 0)^2 := sq_pos_of_pos (partition_pos a 0 ha.le (by norm_num))
  have hD1 : 0<(Z a b)^2 := sq_pos_of_pos (partition_pos a b ha.le hb.le)
  unfold bad
  apply (div_lt_div_iff₀ hD0 hD1).2
  have hm := mul_pos (sq_pos_of_pos hq) hpos
  nlinarith only [hm]

theorem uniform_factor (x : ℝ) :
    bracket (x^2) (x^3) =
    x^2*(1-x)^2*(2+x-x^3+4*x^4+3*x^5+2*x^6+x^7) := by
  unfold bracket
  ring

theorem uniform_bracket_pos (x : ℝ) (hx : 0<x) (hx1 : x<1) :
    0<bracket (x^2) (x^3) := by
  rw [uniform_factor]
  have hq : 0<1-x := sub_pos.mpr hx1
  have hx3 : x^3<x := by
    nlinarith [mul_pos hx (mul_pos (sub_pos.mpr hx1) (by positivity : 0<1+x))]
  have hfactor : 0<2+x-x^3+4*x^4+3*x^5+2*x^6+x^7 := by
    have h4 : 0≤x^4 := by positivity
    have h5 : 0≤x^5 := by positivity
    have h6 : 0≤x^6 := by positivity
    have h7 : 0≤x^7 := by positivity
    linarith
  positivity

theorem all_uniform_x (x : ℝ) (hx : 0<x) (hx1 : x<1) :
    bad (x^2) 0 < bad (x^2) (x^3) := by
  apply bad_increase
  · positivity
  · nlinarith [mul_pos hx (sub_pos.mpr hx1)]
  · positivity
  · exact uniform_bracket_pos x hx hx1

def closedFourth (a b : ℝ) : ℝ := (1-b^2)*(Z a 0/Z a b)^2

theorem closedFourth_pos (a b : ℝ) (ha : 0<a) (hb : 0<b) (hb1 : b<1) :
    0<closedFourth a b := by
  unfold closedFourth
  have hb2 : 0<1-b^2 := by nlinarith [mul_pos hb (sub_pos.mpr hb1)]
  have h0 := partition_pos a 0 ha.le (by norm_num)
  have h1 := partition_pos a b ha.le hb.le
  positivity

theorem covariance_gap_identity (q badFull badClosed : ℝ) :
    (1-q)*(1-badFull)-((1-badFull)-q*(1-badClosed)) = q*(badFull-badClosed) := by ring

theorem all_uniform_negative_association (x : ℝ) (hx : 0<x) (hx1 : x<1) :
  let a:=x^2; let b:=x^3; let q:=closedFourth a b
  let F:=bad a b; let F0:=bad a 0
  (1-q)*(1-F) > (1-F)-q*(1-F0) := by
  dsimp
  have hq : 0<closedFourth (x^2) (x^3) := by
    apply closedFourth_pos
    · positivity
    · positivity
    · nlinarith [mul_pos hx (sub_pos.mpr hx1),mul_pos (sq_pos_of_pos hx) (sub_pos.mpr hx1)]
  have hf := all_uniform_x x hx hx1
  have h := mul_pos hq (sub_pos.mpr hf)
  have he := covariance_gap_identity (closedFourth (x^2) (x^3)) (bad (x^2) (x^3)) (bad (x^2) 0)
  linarith


def loopWeight (a b : ℝ) (m : ℕ) : ℝ :=
  (if m.testBit 0 then a else 1) * (if m.testBit 1 then a else 1) *
  (if m.testBit 2 then a else 1) * (if m.testBit 3 then b else 1)

def evenMasks : List ℕ := [0,3,5,6,9,10,12,15]

def zClosed (a b : ℝ) (k : ℕ) : ℝ :=
  ((evenMasks.filter (fun m=>(m &&& k)==0)).map (loopWeight a b)).sum

def parityCheck (m : ℕ) : Bool :=
  !(m.testBit 0 ^^ m.testBit 1 ^^ m.testBit 2 ^^ m.testBit 3)

theorem even_mask_exact : (List.range 16).filter parityCheck=evenMasks := by decide

theorem z_all (a b : ℝ) : zClosed a b 0=Z a b := by
  norm_num [zClosed,evenMasks,loopWeight,Z,Nat.testBit]
  ring

theorem z_pair (a b : ℝ) :
    zClosed a b 3=1+a*b ∧ zClosed a b 5=1+a*b ∧ zClosed a b 6=1+a*b := by
  norm_num [zClosed,evenMasks,loopWeight,Nat.testBit]

theorem z_triple (a b : ℝ) : zClosed a b 7=1 := by
  norm_num [zClosed,evenMasks,loopWeight,Nat.testBit]

theorem z_fourth (a b : ℝ) : zClosed a b 8=Z a 0 := by
  norm_num [zClosed,evenMasks,loopWeight,Z,Nat.testBit]
  ring

def closedInd (m k : ℕ) : ℤ := if m &&& k=0 then 1 else 0

def notB (m : ℕ) : ℤ :=
  if (if m.testBit 0 then (1:ℕ) else 0)+(if m.testBit 1 then 1 else 0)+
      (if m.testBit 2 then 1 else 0)≤1 then 1 else 0

theorem notB_inclusion_exclusion : ∀ m : Fin 16,
    notB m.val = closedInd m.val 3+closedInd m.val 5+closedInd m.val 6-2*closedInd m.val 7 := by decide

theorem closed_formula (a b : ℝ) (h : Z a b≠0) :
    (1-a^2)^2*(zClosed a b 3/Z a b)^2+
    (1-a^2)^2*(zClosed a b 5/Z a b)^2+
    (1-a^2)^2*(zClosed a b 6/Z a b)^2-
    2*(1-a^2)^3*(zClosed a b 7/Z a b)^2 = bad a b := by
  have ⟨h3,h5,h6⟩ := z_pair a b
  rw [h3,h5,h6,z_triple]
  unfold bad
  field_simp
  unfold N
  ring


theorem bracket_decreases (a b c : ℝ) (ha : 0<a) (ha1 : a<1) (hbc : b≤c) :
    bracket a c≤bracket a b := by
  have h2 : 0<a^2 := sq_pos_of_pos ha
  have h2lt : a^2<1 := by nlinarith [mul_pos ha (sub_pos.mpr ha1)]
  have h4 : a^4≤a^2 := by nlinarith [mul_nonneg h2.le (sub_nonneg.mpr h2lt.le)]
  have hcoef : 0≤3+6*a^2-a^4 := by nlinarith
  unfold bracket
  linarith [mul_le_mul_of_nonneg_right hbc hcoef]

theorem grid_bracket_pos (x : ℝ) (hx : 0<x) (hx1 : x<1) :
    0<bracket (x^24) (x^42) := by
  let y:=x^12
  have hy : 0<y := by dsimp [y]; positivity
  have hy1 : y<1 := by dsimp [y]; exact pow_lt_one₀ hx.le hx1 (by decide)
  have hb : x^42≤y^3 := by
    dsimp [y]
    rw [←pow_mul]
    exact (pow_lt_pow_right_of_lt_one₀ hx hx1 (by decide : 36<42)).le
  have ha : y^2=x^24 := by dsimp [y]; rw [←pow_mul]
  rw [←ha]
  exact (uniform_bracket_pos y hy hy1).trans_le
    (bracket_decreases (y^2) (x^42) (y^3) (by positivity)
      (pow_lt_one₀ hy.le hy1 (by decide)) hb)

theorem grid_all_x (x : ℝ) (hx : 0<x) (hx1 : x<1) :
    bad (x^24) 0<bad (x^24) (x^42) :=
  bad_increase _ _ (by positivity) (pow_lt_one₀ hx.le hx1 (by decide)) (by positivity)
    (grid_bracket_pos x hx hx1)

theorem grid_negative_association (x : ℝ) (hx : 0<x) (hx1 : x<1) :
    let q:=closedFourth (x^24) (x^42)
    let F:=bad (x^24) (x^42)
    let F0:=bad (x^24) 0
    (1-q)*(1-F) > (1-F)-q*(1-F0) := by
  dsimp
  have hq := closedFourth_pos (x^24) (x^42) (by positivity) (by positivity)
    (pow_lt_one₀ hx.le hx1 (by decide))
  have hf:=grid_all_x x hx hx1
  have hg:=mul_pos hq (sub_pos.mpr hf)
  have he:=covariance_gap_identity (closedFourth (x^24) (x^42)) (bad (x^24) (x^42)) (bad (x^24) 0)
  linarith

theorem z_pairs_fourth (a b : ℝ) :
    zClosed a b 11=1 ∧ zClosed a b 13=1 ∧ zClosed a b 14=1 ∧ zClosed a b 15=1 := by
  norm_num [zClosed,evenMasks,loopWeight,Nat.testBit]

theorem joint_closed_formula (a b : ℝ) (h : Z a b≠0) (h0 : Z a 0≠0) :
    (1-b^2)*
    ((1-a^2)^2*(zClosed a b 11/Z a b)^2+
     (1-a^2)^2*(zClosed a b 13/Z a b)^2+
     (1-a^2)^2*(zClosed a b 14/Z a b)^2-
     2*(1-a^2)^3*(zClosed a b 15/Z a b)^2) =
    closedFourth a b * bad a 0 := by
  obtain ⟨h11,h13,h14,h15⟩:=z_pairs_fourth a b
  rw [h11,h13,h14,h15]
  unfold closedFourth bad
  field_simp
  unfold N
  ring
end
end ParallelDRC
#print axioms ParallelDRC.closed_event_inclusion
#print axioms ParallelDRC.numerator_factor
#print axioms ParallelDRC.bad_increase
#print axioms ParallelDRC.uniform_factor
#print axioms ParallelDRC.uniform_bracket_pos
#print axioms ParallelDRC.all_uniform_x
#print axioms ParallelDRC.closedFourth_pos
#print axioms ParallelDRC.covariance_gap_identity
#print axioms ParallelDRC.all_uniform_negative_association

#print axioms ParallelDRC.even_mask_exact
#print axioms ParallelDRC.z_all
#print axioms ParallelDRC.z_pair
#print axioms ParallelDRC.z_triple
#print axioms ParallelDRC.z_fourth
#print axioms ParallelDRC.notB_inclusion_exclusion
#print axioms ParallelDRC.closed_formula

#print axioms ParallelDRC.bracket_decreases
#print axioms ParallelDRC.grid_bracket_pos
#print axioms ParallelDRC.grid_all_x
#print axioms ParallelDRC.grid_negative_association
#print axioms ParallelDRC.z_pairs_fourth
#print axioms ParallelDRC.joint_closed_formula
