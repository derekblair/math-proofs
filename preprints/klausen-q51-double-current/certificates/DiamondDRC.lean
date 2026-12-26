
import Mathlib
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace BrianDiamondMonotonicity

def F (t : ℚ) : ℚ := 2*t^2/(1+t^4)
def iter (x : ℚ) : Nat → ℚ
  | 0 => x
  | n+1 => F (iter x n)

theorem F_mono {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    F a ≤ F b := by
  have hbs : 0 ≤ b := le_trans ha hab
  have ha1 : a ≤ 1 := le_trans hab hb
  have hsq : 0 ≤ b^2-a^2 := by nlinarith
  have ha2 : a^2 ≤ 1 := by nlinarith
  have hb2 : b^2 ≤ 1 := by nlinarith
  have hab2 : a^2*b^2 ≤ 1 := by
    calc
      a^2*b^2 ≤ 1*b^2 := mul_le_mul_of_nonneg_right ha2 (by positivity)
      _ ≤ 1 := by simpa using hb2
  have hmul := mul_nonneg hsq (sub_nonneg.mpr hab2)
  unfold F
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

def grid (n : ℕ) : ℚ := (n : ℚ)/1000000000000000
theorem step {x : ℚ} {l u l' u' : ℕ}
    (hlo : grid l ≤ x) (hhi : x ≤ grid u)
    (hu : grid u ≤ 1)
    (hl' : grid l' ≤ F (grid l))
    (hu' : F (grid u) ≤ grid u') :
    grid l' ≤ F x ∧ F x ≤ grid u' := by
  have hnon : 0 ≤ grid l := by unfold grid; positivity
  exact ⟨le_trans hl' (F_mono hnon hlo (le_trans hhi hu)),
    le_trans (F_mono (le_trans hnon hlo) hhi hu) hu'⟩

def x1 : ℚ := 543/1000
theorem x1_bounds : grid 3179105571 ≤ iter x1 16 ∧ iter x1 16 ≤ grid 3179105572 := by
  have h0 : grid 543000000000000 ≤ iter x1 0 ∧ iter x1 0 ≤ grid 543000000000000 := by norm_num [grid,iter,x1]
  have h1 : grid 542532436553428 ≤ iter x1 1 ∧ iter x1 1 ≤ grid 542532436553429 :=
    step h0.1 h0.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h2 : grid 541747567166882 ≤ iter x1 2 ∧ iter x1 2 ≤ grid 541747567166884 :=
    step h1.1 h1.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h3 : grid 540430031174722 ≤ iter x1 3 ∧ iter x1 3 ≤ grid 540430031174726 :=
    step h2.1 h2.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h4 : grid 538218280584803 ≤ iter x1 4 ∧ iter x1 4 ≤ grid 538218280584810 :=
    step h3.1 h3.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h5 : grid 534505414430350 ≤ iter x1 5 ∧ iter x1 5 ≤ grid 534505414430363 :=
    step h4.1 h4.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h6 : grid 528273238373632 ≤ iter x1 6 ∧ iter x1 6 ≤ grid 528273238373655 :=
    step h5.1 h5.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h7 : grid 517816862322290 ≤ iter x1 7 ∧ iter x1 7 ≤ grid 517816862322329 :=
    step h6.1 h6.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h8 : grid 500299099550733 ≤ iter x1 8 ∧ iter x1 8 ≤ grid 500299099550799 :=
    step h7.1 h7.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h9 : grid 471085048582452 ≤ iter x1 9 ∧ iter x1 9 ≤ grid 471085048582562 :=
    step h8.1 h8.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h10 : grid 423009459538955 ≤ iter x1 10 ∧ iter x1 10 ≤ grid 423009459539135 :=
    step h9.1 h9.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h11 : grid 346770937452494 ≤ iter x1 11 ∧ iter x1 11 ≤ grid 346770937452772 :=
    step h10.1 h10.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h12 : grid 237072084232522 ≤ iter x1 12 ∧ iter x1 12 ≤ grid 237072084232892 :=
    step h11.1 h11.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h13 : grid 112052395511008 ≤ iter x1 13 ∧ iter x1 13 ≤ grid 112052395511356 :=
    step h12.1 h12.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h14 : grid 25107520564501 ≤ iter x1 14 ∧ iter x1 14 ≤ grid 25107520564658 :=
    step h13.1 h13.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h15 : grid 1260774676776 ≤ iter x1 15 ∧ iter x1 15 ≤ grid 1260774676793 :=
    step h14.1 h14.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h16 : grid 3179105571 ≤ iter x1 16 ∧ iter x1 16 ≤ grid 3179105572 :=
    step h15.1 h15.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  exact h16

def x2 : ℚ := 1359/2500
theorem x2_bounds : grid 231002703529257 ≤ iter x2 16 ∧ iter x2 16 ≤ grid 231002703533705 := by
  have h0 : grid 543600000000000 ≤ iter x2 0 ∧ iter x2 0 ≤ grid 543600000000000 := by norm_num [grid,iter,x2]
  have h1 : grid 543539598031833 ≤ iter x2 1 ∧ iter x2 1 ≤ grid 543539598031834 :=
    step h0.1 h0.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h2 : grid 543438208323880 ≤ iter x2 2 ∧ iter x2 2 ≤ grid 543438208323883 :=
    step h1.1 h1.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h3 : grid 543268016675258 ≤ iter x2 3 ∧ iter x2 3 ≤ grid 543268016675264 :=
    step h2.1 h2.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h4 : grid 542982333147127 ≤ iter x2 4 ∧ iter x2 4 ≤ grid 542982333147138 :=
    step h3.1 h3.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h5 : grid 542502780557142 ≤ iter x2 5 ∧ iter x2 5 ≤ grid 542502780557162 :=
    step h4.1 h4.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h6 : grid 541697785090722 ≤ iter x2 6 ∧ iter x2 6 ≤ grid 541697785090757 :=
    step h5.1 h5.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h7 : grid 540346462687478 ≤ iter x2 7 ∧ iter x2 7 ≤ grid 540346462687538 :=
    step h6.1 h6.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h8 : grid 538077993105251 ≤ iter x2 8 ∧ iter x2 8 ≤ grid 538077993105353 :=
    step h7.1 h7.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h9 : grid 534269918570731 ≤ iter x2 9 ∧ iter x2 9 ≤ grid 534269918570904 :=
    step h8.1 h8.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h10 : grid 527877997747601 ≤ iter x2 10 ∧ iter x2 10 ≤ grid 527877997747892 :=
    step h9.1 h9.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h11 : grid 517154018777679 ≤ iter x2 11 ∧ iter x2 11 ≤ grid 517154018778168 :=
    step h10.1 h10.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h12 : grid 499190191707743 ≤ iter x2 12 ∧ iter x2 12 ≤ grid 499190191708562 :=
    step h11.1 h11.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h13 : grid 469243512987427 ≤ iter x2 13 ∧ iter x2 13 ≤ grid 469243512988787 :=
    step h12.1 h12.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h14 : grid 420015182881484 ≤ iter x2 14 ∧ iter x2 14 ≤ grid 420015182883694 :=
    step h13.1 h13.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h15 : grid 342176476277880 ≤ iter x2 15 ∧ iter x2 15 ≤ grid 342176476281265 :=
    step h14.1 h14.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  have h16 : grid 231002703529257 ≤ iter x2 16 ∧ iter x2 16 ≤ grid 231002703533705 :=
    step h15.1 h15.2 (by norm_num [grid]) (by norm_num [grid,F]) (by norm_num [grid,F])
  exact h16

def evenMasks : List Nat := [0, 23, 37, 50, 75, 92, 110, 121, 137, 158, 172, 187, 194, 213, 231, 240, 259, 276, 294, 305, 328, 351, 365, 378, 394, 413, 431, 440, 449, 470, 484, 499]
def bCoeff : List (Nat × Int) := [(0, 1), (15, -1), (43, -1), (47, 1), (71, -1), (75, -1), (77, -1), (78, -1), (79, 4), (99, -1), (103, 1), (105, -1), (106, -1), (107, 4), (109, 1), (110, 1), (111, -4), (139, -1), (141, -1), (142, -1), (143, 3), (169, -1), (170, -1), (171, 3), (173, 1), (174, 1), (175, -3), (195, -1), (197, -1), (198, -1), (199, 3), (203, 2), (205, 2), (206, 2), (207, -6), (225, -1), (226, -1), (227, 3), (229, 1), (230, 1), (231, -3), (233, 2), (234, 2), (235, -6), (237, -2), (238, -2), (239, 6), (263, -1), (267, -1), (270, -1), (271, 3), (291, -1), (295, 1), (298, -1), (299, 3), (302, 1), (303, -3), (325, -1), (327, 2), (329, -1), (331, 2), (332, -1), (333, 3), (334, 2), (335, -6), (353, -1), (355, 2), (357, 1), (359, -2), (360, -1), (361, 3), (362, 2), (363, -6), (364, 1), (365, -3), (366, -2), (367, 6), (387, -1), (389, -1), (390, -1), (391, 3), (393, -1), (395, 3), (396, -1), (397, 3), (398, 3), (399, -7), (417, -1), (418, -1), (419, 3), (421, 1), (422, 1), (423, -3), (424, -1), (425, 3), (426, 3), (427, -7), (428, 1), (429, -3), (430, -3), (431, 7), (449, -1), (451, 2), (452, -1), (453, 4), (454, 2), (455, -6), (457, 2), (459, -4), (460, 2), (461, -6), (462, -4), (463, 10), (480, -1), (481, 4), (482, 2), (483, -6), (484, 1), (485, -4), (486, -2), (487, 6), (488, 2), (489, -6), (490, -4), (491, 10), (492, -2), (493, 6), (494, 4), (495, -10)]
def has (m j : Nat) : Bool := (m / 2^j) % 2 == 1
def otherWeight (a b m : Nat) : Nat :=
  (List.range 9).foldl (fun z j => z * if j==4 then 1 else if has m j then a else b) 1
def loopZ (a b d k : Nat) : Nat :=
  (evenMasks.filter (fun m => Nat.land m d == 0 && has m 4 == (k == 1))).foldl
    (fun z m => z+otherWeight a b m) 0
def closedFactor (a b d : Nat) : Nat :=
  (List.range 9).foldl (fun z j =>
    z * if j==4 then 1 else if has d j then b^2-a^2 else b^2) 1
def closedCoeff (a b d k : Nat) : Nat :=
  let z0 := loopZ a b d 0
  let z1 := loopZ a b d 1
  (if k == 0 then z0^2 else if k == 1 then 2*z0*z1 else z1^2) * closedFactor a b d
def numeratorCoeff (a b k : Nat) : Int :=
  bCoeff.foldl (fun s p => s+p.2*(closedCoeff a b p.1 k : Int)) 0
def denomCoeff (a b k : Nat) : Nat := closedCoeff a b 0 k

theorem coeff1 :
    numeratorCoeff 543 1000 0 = 4867485361107266280775822035936664457477206287990000000000000000000000000000000000000000000000000 ∧
    numeratorCoeff 543 1000 1 = 7197516393713812240353018793467930062917224000000000000000000000000000000000000000000000000000000 ∧
    numeratorCoeff 543 1000 2 = 3137296870125622010877011382545930900994891948774000000000000000000000000000000000000000000000000 ∧
    denomCoeff 543 1000 0 = 5735027631169739023177986441036086898188449000000000000000000000000000000000000000000000000000000 ∧
    denomCoeff 543 1000 1 = 8707197305075651072137222055392013982972000000000000000000000000000000000000000000000000000000000 ∧
    denomCoeff 543 1000 2 = 3304922390323910867266680192272585604000000000000000000000000000000000000000000000000000000000000 := by decide

theorem coeff2 :
    numeratorCoeff 1359 2500 0 = 26535465752872199784543669978160678624643472223479295126162469387054443359375000000000000000000000000000000000 ∧
    numeratorCoeff 1359 2500 1 = 39288934572345150603347951592703853274217520760954357683658599853515625000000000000000000000000000000000000000 ∧
    numeratorCoeff 1359 2500 2 = 17130067913913245643870540538934624435676736446520718126557767391204833984375000000000000000000000000000000000 ∧
    denomCoeff 1359 2500 0 = 31233984264179540921972394118438001124465140464031719602644443511962890625000000000000000000000000000000000000 ∧
    denomCoeff 1359 2500 1 = 47476642524460925779057863819713644624393037374829873442649841308593750000000000000000000000000000000000000000 ∧
    denomCoeff 1359 2500 2 = 18041499015388749300622346610221693600499202148057520389556884765625000000000000000000000000000000000000000000 := by decide

def poly (a b c : Nat) (t : ℚ) : ℚ := a + b*t + c*t^2
theorem poly_mono (a b c : Nat) {s t : ℚ} (hs : 0 ≤ s) (h : s ≤ t) :
    poly a b c s ≤ poly a b c t := by
  have hsq : s^2 ≤ t^2 := by nlinarith
  unfold poly
  gcongr
def N1 := poly 4867485361107266280775822035936664457477206287990000000000000000000000000000000000000000000000000 7197516393713812240353018793467930062917224000000000000000000000000000000000000000000000000000000 3137296870125622010877011382545930900994891948774000000000000000000000000000000000000000000000000
def Z1 := poly 5735027631169739023177986441036086898188449000000000000000000000000000000000000000000000000000000 8707197305075651072137222055392013982972000000000000000000000000000000000000000000000000000000000 3304922390323910867266680192272585604000000000000000000000000000000000000000000000000000000000000
def N2 := poly 26535465752872199784543669978160678624643472223479295126162469387054443359375000000000000000000000000000000000 39288934572345150603347951592703853274217520760954357683658599853515625000000000000000000000000000000000000000 17130067913913245643870540538934624435676736446520718126557767391204833984375000000000000000000000000000000000
def Z2 := poly 31233984264179540921972394118438001124465140464031719602644443511962890625000000000000000000000000000000000000 47476642524460925779057863819713644624393037374829873442649841308593750000000000000000000000000000000000000000 18041499015388749300622346610221693600499202148057520389556884765625000000000000000000000000000000000000000000
theorem bound1 : 8487/10000 * Z1 (grid 3179105572) < N1 (grid 3179105571) := by norm_num [N1,Z1,poly,grid]
theorem bound2 : N2 (grid 231002703533705) < 8463/10000 * Z2 (grid 231002703529257) := by norm_num [N2,Z2,poly,grid]
theorem strict_probability_drop :
    N2 (iter x2 16) / Z2 (iter x2 16) <
    N1 (iter x1 16) / Z1 (iter x1 16) := by
  have h1 := x1_bounds
  have h2 := x2_bounds
  have hN1 : N1 (grid 3179105571) ≤ N1 (iter x1 16) :=
    poly_mono _ _ _ (by norm_num [grid]) h1.1
  have hZ1 : Z1 (iter x1 16) ≤ Z1 (grid 3179105572) :=
    poly_mono _ _ _ (by exact le_trans (by norm_num [grid]) h1.1) h1.2
  have hN2 : N2 (iter x2 16) ≤ N2 (grid 231002703533705) :=
    poly_mono _ _ _ (by exact le_trans (by norm_num [grid]) h2.1) h2.2
  have hZ2 : Z2 (grid 231002703529257) ≤ Z2 (iter x2 16) :=
    poly_mono _ _ _ (by norm_num [grid]) h2.1
  have hp1 : 0 < Z1 (iter x1 16) := by
    unfold Z1 poly
    have ht : 0 ≤ iter x1 16 := le_trans (by norm_num [grid]) h1.1
    positivity
  have hp2 : 0 < Z2 (iter x2 16) := by
    unfold Z2 poly
    have ht : 0 ≤ iter x2 16 := le_trans (by norm_num [grid]) h2.1
    positivity
  have hh1 : (8487/10000 : ℚ) < N1 (iter x1 16) / Z1 (iter x1 16) := by
    apply (lt_div_iff₀ hp1).2
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hZ1 (by norm_num)) (lt_of_lt_of_le bound1 hN1)
  have hh2 : N2 (iter x2 16) / Z2 (iter x2 16) < (8463/10000 : ℚ) := by
    apply (div_lt_iff₀ hp2).2
    exact lt_of_le_of_lt hN2 (lt_of_lt_of_le bound2 (mul_le_mul_of_nonneg_left hZ2 (by norm_num)))
  exact lt_trans hh2 (lt_trans (by norm_num) hh1)

#print axioms F_mono
#print axioms step
#print axioms x1_bounds
#print axioms x2_bounds
#print axioms coeff1
#print axioms coeff2
#print axioms poly_mono
#print axioms bound1
#print axioms bound2
#print axioms strict_probability_drop
end BrianDiamondMonotonicity
