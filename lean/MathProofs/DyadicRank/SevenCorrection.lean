import MathProofs.DyadicRank.CycleKernel

/-! The seven-cycle instance of the kernel method. A closed seven-walk on a
loopless host has one of 162 loopless kernels, in 20 orbits under rotation and
reflection. A kernel decision checks the orbit identity on 20 canonical
labelings, one per orbit, and a certificate moves each loopless canonical labeling
onto one of them. Each representative lists its surviving positions in the order of
its closed form. Closed forms for the twenty kernel-restricted seven-walk sums
then give the corrected seven-cycle count of a simple host. -/
noncomputable section
namespace DyadicRank.Seven
open Finset Matrix
open CycleKernel (hom holds deg pow_two_apply pow_three_apply pow_four_apply trace_three)
variable {V : Type}

/-- Orbit representatives as equations between positions, each with its
Möbius weight times the orbit size. -/
def shapes : CycleKernel.Shapes 7 :=
  [(1, []), (-7, [(0,2)]), (-7, [(0,3)]), (7, [(0,2),(1,3)]), (14, [(0,3),(1,6)]),
   (14, [(0,2),(2,4)]), (7, [(0,5),(1,3)]), (7, [(0,5),(1,4)]), (7, [(0,3),(1,4)]),
   (7, [(0,3),(1,5)]), (-7, [(0,2),(3,5),(4,6)]), (-7, [(0,5),(1,3),(2,6)]),
   (-14, [(0,3),(1,5),(2,4)]), (-14, [(0,2),(2,4),(1,3)]), (-28, [(0,2),(2,4),(3,5)]),
   (-28, [(0,2),(2,4),(3,6)]), (-7, [(0,3),(1,5),(2,6)]), (28, [(0,2),(2,4),(1,3),(3,5)]),
   (14, [(0,2),(2,5),(1,3),(4,6)]), (14, [(0,2),(2,5),(1,4),(3,6)])]

/-- One canonical labeling in each orbit of the loopless labelings. -/
def reps : List (List ℕ) :=
  [[0,1,0,1,0,1,6], [0,1,0,1,0,5,6], [0,1,0,1,4,0,4], [0,1,0,1,4,0,6], [0,1,0,1,4,5,4],
   [0,1,0,1,4,5,6], [0,1,0,3,0,1,3], [0,1,0,3,0,1,6], [0,1,0,3,0,5,6], [0,1,0,3,1,3,6],
   [0,1,0,3,1,5,3], [0,1,0,3,1,5,6], [0,1,0,3,4,3,6], [0,1,0,3,4,5,3], [0,1,0,3,4,5,6],
   [0,1,2,0,1,2,6], [0,1,2,0,1,5,6], [0,1,2,0,4,1,6], [0,1,2,0,4,5,6], [0,1,2,3,4,5,6]]

/-- For each loopless canonical labeling, a motion onto an entry of `reps` and its index. -/
def certs : List ((ZMod 7 × Bool) × ℕ) :=
  [((0,false),0), ((6,false),0), ((0,false),1), ((5,false),0), ((0,false),2), ((0,false),3),
   ((3,false),2), ((3,true),3), ((6,false),1), ((0,false),4), ((0,false),5), ((0,false),6),
   ((0,false),7), ((2,false),2), ((2,false),3), ((2,true),3), ((4,true),7), ((0,false),8),
   ((4,false),0), ((5,false),6), ((2,true),7), ((6,false),2), ((0,false),9), ((6,false),3),
   ((0,false),10), ((0,false),11), ((5,false),1), ((5,false),7), ((0,true),3), ((5,false),8),
   ((2,true),10), ((4,false),9), ((2,true),11), ((6,false),4), ((3,false),4), ((0,false),12),
   ((6,false),5), ((0,false),13), ((4,false),12), ((0,false),14), ((3,false),0), ((3,false),6),
   ((3,false),7), ((4,false),6), ((0,false),15), ((1,true),7), ((6,false),15), ((0,false),16),
   ((5,false),2), ((2,false),0), ((5,true),3), ((2,false),6), ((4,true),10), ((6,false),9),
   ((2,false),7), ((4,true),11), ((5,false),3), ((0,true),7), ((3,false),1), ((3,false),8),
   ((5,false),15), ((4,false),10), ((0,false),17), ((6,false),10), ((6,true),10),
   ((2,false),17), ((6,false),11), ((6,false),16), ((4,false),13), ((0,false),18),
   ((1,false),6), ((5,true),7), ((6,false),6), ((1,false),10), ((6,false),7), ((3,true),10),
   ((1,false),13), ((1,false),2), ((4,false),2), ((1,false),4), ((1,false),0), ((1,false),1),
   ((1,false),3), ((4,true),3), ((1,false),5), ((1,true),3), ((5,false),9), ((4,false),4),
   ((5,false),12), ((1,false),7), ((3,false),3), ((1,false),8), ((3,true),7), ((1,false),9),
   ((1,false),11), ((6,false),8), ((3,true),11), ((1,false),12), ((1,false),14),
   ((4,false),15), ((3,false),15), ((4,false),16), ((1,true),10), ((2,false),15),
   ((4,false),17), ((3,false),9), ((3,false),10), ((3,false),11), ((1,true),11),
   ((6,false),17), ((3,false),16), ((4,false),18), ((4,false),1), ((5,false),10),
   ((0,true),10), ((5,false),13), ((4,false),7), ((1,false),15), ((1,false),16), ((6,true),3),
   ((5,true),10), ((5,true),11), ((4,false),8), ((1,false),17), ((3,false),17), ((1,false),18),
   ((5,false),4), ((4,false),3), ((2,false),9), ((2,false),12), ((6,true),7), ((2,false),10),
   ((2,false),13), ((2,false),4), ((2,false),1), ((2,false),5), ((6,false),12), ((2,false),8),
   ((2,false),11), ((2,false),14), ((5,false),5), ((5,false),11), ((0,true),11), ((4,false),5),
   ((5,false),14), ((5,false),16), ((5,false),17), ((4,false),11), ((5,false),18),
   ((6,false),13), ((2,false),16), ((6,true),11), ((2,false),18), ((3,false),12),
   ((3,false),13), ((3,false),5), ((3,false),14), ((6,false),14), ((6,false),18),
   ((3,false),18), ((4,false),14), ((0,false),19)]

/-- The orbit identity on `reps`, and the certificate for the 162 loopless canonical labelings. -/
theorem table : CycleKernel.Table shapes reps certs := ⟨by decide +kernel, by decide +kernel⟩

theorem cases_seven :
    ∀ i : ZMod 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide

/-- Seven vertices as a closed walk. -/
def tuple : (V × V × V × V × V × V × V) ≃ (ZMod 7 → V) where
  toFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3, x 4, x 5, x 6)
  left_inv _ := rfl
  right_inv x := by funext i; rcases cases_seven i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-! The evaluations are stated as propositional rewrites, so that `simp`
also rewrites the `Decidable` instances of the kernel tests. -/
section
variable (a b c d e f g : V)
theorem tuple_0 : tuple (a,b,c,d,e,f,g) 0 = a := rfl.trans rfl
theorem tuple_1 : tuple (a,b,c,d,e,f,g) 1 = b := rfl.trans rfl
theorem tuple_2 : tuple (a,b,c,d,e,f,g) 2 = c := rfl.trans rfl
theorem tuple_3 : tuple (a,b,c,d,e,f,g) 3 = d := rfl.trans rfl
theorem tuple_4 : tuple (a,b,c,d,e,f,g) 4 = e := rfl.trans rfl
theorem tuple_5 : tuple (a,b,c,d,e,f,g) 5 = f := rfl.trans rfl
theorem tuple_6 : tuple (a,b,c,d,e,f,g) 6 = g := rfl.trans rfl
end

theorem walk_tuple (A : Mat V) (a b c d e f g : V) :
    CycleKernel.walk A (tuple (a,b,c,d,e,f,g)) =
      A a b * A b c * A c d * A d e * A e f * A f g * A g a := by
  show ∏ i : Fin 7, _ = _
  rw [Fin.prod_univ_seven]
  rfl

variable [Fintype V] [DecidableEq V]

theorem hom_eq (A : Mat V) (cs : List (ZMod 7 × ZMod 7)) :
    hom A cs = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ g, if holds (tuple (a,b,c,d,e,f,g)) cs then
      A a b * A b c * A c d * A d e * A e f * A f g * A g a else 0 := by
  rw [CycleKernel.hom, ← tuple.sum_comp]
  simp only [Fintype.sum_prod_type, walk_tuple]

theorem pow_five_apply (A : Mat V) (a b : V) :
    (A^5) a b = ∑ c, ∑ d, ∑ e, ∑ f, A a c * (A c d * (A d e * (A e f * A f b))) := by
  rw [pow_succ', mul_apply]
  simp only [pow_four_apply, mul_sum]

theorem trace_seven (A : Mat V) : trace (A^7) = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ g,
    A a b * (A b c * (A c d * (A d e * (A e f * (A f g * A g a))))) := by
  rw [show A^7 = A * (A * (A * (A * (A * (A * A))))) by simp only [pow_succ', pow_zero, mul_one]]
  simp only [trace, diag_apply, mul_apply, mul_sum]

theorem trace_five (A : Mat V) :
    trace (A^5) = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, A a b * (A b c * (A c d * (A d e * A e a))) := by
  rw [show A^5 = A * (A * (A * (A * A))) by simp only [pow_succ', pow_zero, mul_one]]
  simp only [trace, diag_apply, mul_apply, mul_sum]

section
variable (A : Mat V)

theorem pow_three_comm (hA : ∀ a b, A b a = A a b) (a b : V) : (A^3) b a = (A^3) a b := by
  simp only [pow_three_apply]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
  rw [hA c b, hA d c, hA a d]
  ring

theorem hom_nil : hom (k := 7) A [] = trace (A^7) := by
  rw [hom_eq, trace_seven]
  simp only [holds, List.all_nil, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => sum_congr rfl fun e _ => sum_congr rfl fun f _ =>
    sum_congr rfl fun g _ => ?_
  ring

theorem hom_03 : hom (k := 7) A [(0,3)] = ∑ a, (A^3) a a * (A^4) a a := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq, tuple_0,
    tuple_3, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => ?_
  rw [pow_three_apply, pow_four_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
  ring

variable (hA : ∀ a b, A b a = A a b) (hI : ∀ a b, A a b * A a b = A a b)
include hA hI

theorem hom_02 : hom (k := 7) A [(0,2)] = ∑ a, deg A a * (A^5) a a := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq, tuple_0,
    tuple_2, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => ?_
  rw [deg, pow_five_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
  rw [hA a b, hI a b]
  ring

theorem hom_0213 : hom (k := 7) A [(0,2),(1,3)] = trace (A^5) := by
  rw [hom_eq, trace_five]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_2, tuple_3, ite_and, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
  rw [hA a b, hI a b, hI a b]
  ring

theorem hom_0316 : hom (k := 7) A [(0,3),(1,6)] = ∑ a, ∑ b, A a b * (A^2) a b * (A^3) a b := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_3, tuple_6, ite_and, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [pow_two_apply, pow_three_apply, mul_assoc]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
  rw [hA c b, hA a c, hA a b]
  linear_combination (A c b * A a c * A a e * A e f * A f b) * hI a b

theorem hom_0224 : hom (k := 7) A [(0,2),(2,4)] = ∑ a, deg A a ^ 2 * (A^3) a a := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_2, tuple_4, ite_and, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => ?_
  rw [show deg A a ^ 2 * (A^3) a a = deg A a * (deg A a * (A^3) a a) by ring]
  simp only [deg, pow_three_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => sum_congr rfl fun f _ =>
    sum_congr rfl fun g _ => ?_
  rw [hA a b, hA a d]
  linear_combination (A a d * A a d * A a f * A f g * A g a) * hI a b +
    (A a b * A a f * A f g * A g a) * hI a d

theorem hom_0513 :
    hom (k := 7) A [(0,5),(1,3)] = ∑ a, ∑ b, deg A a * A a b * deg A b * (A^2) a b := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_3, tuple_5, ite_and, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [show deg A a * A a b * deg A b * (A^2) a b =
    A a b * (deg A b * ((A^2) a b * deg A a)) by ring]
  simp only [deg, pow_two_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun e _ => sum_congr rfl fun g _ => ?_
  rw [hA b c, hA e b, hA a e, hA a g]
  linear_combination (A a g * A a g * A a b * A e b * A a e) * hI b c +
    (A b c * A a b * A e b * A a e) * hI a g

theorem hom_0514 : hom (k := 7) A [(0,5),(1,4)] = ∑ a, ∑ b, deg A a * A a b * (A^3) b b := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_4, tuple_5, ite_and, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [show deg A a * A a b * (A^3) b b = A a b * ((A^3) b b * deg A a) by ring]
  simp only [deg, pow_three_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_congr rfl fun g _ => ?_
  rw [hA a b, hA a g]
  linear_combination (A a g * A a g * A b c * A c d * A d b) * hI a b +
    (A a b * A b c * A c d * A d b) * hI a g

theorem hom_0314 : hom (k := 7) A [(0,3),(1,4)] = ∑ a, ∑ b, A a b * (A^2) a b * (A^3) a b := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_3, tuple_4, ite_and, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← pow_three_comm A hA a b, pow_two_apply, pow_three_apply, mul_assoc]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
  rw [hA c b, hA a c]
  linear_combination (A c b * A a c * A b f * A f g * A g a) * hI a b

omit hI in
theorem hom_0315 : hom (k := 7) A [(0,3),(1,5)] = ∑ a, ∑ b, A a b * (A^2) a b ^ 3 := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_3, tuple_5, ite_and, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [pow_three ((A^2) a b), pow_two_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun e _ => sum_congr rfl fun g _ => ?_
  rw [hA c b, hA a c, hA g b, hA a g]
  ring

theorem hom_023546 : hom (k := 7) A [(0,2),(3,5),(4,6)] = ∑ a, deg A a * (A^3) a a := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_2, tuple_3, tuple_4, tuple_5, tuple_6, ite_and,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => ?_
  rw [deg, pow_three_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  rw [hA a b, hA d e]
  linear_combination (A a d * A d e ^ 3 * A e a) * hI a b +
    (A a b * A a d * (A d e + 1) * A e a) * hI d e

theorem hom_051326 : hom (k := 7) A [(0,5),(1,3),(2,6)] = ∑ a, ∑ b, A a b * (A^2) a b ^ 2 := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_2, tuple_3, tuple_5, tuple_6, ite_and,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [pow_two ((A^2) a b), pow_two_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun e _ => ?_
  rw [hA c b, hA a c, hA e b, hA a e]
  linear_combination (A a b * A e b * A a e * A a c * A a c) * hI c b +
    (A a b * A e b * A a e * A c b) * hI a c

theorem hom_031524 : hom (k := 7) A [(0,3),(1,5),(2,4)] = ∑ a, ∑ b, A a b * (A^2) a b ^ 2 := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_2, tuple_3, tuple_4, tuple_5, ite_and,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [pow_two ((A^2) a b), pow_two_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun g _ => ?_
  rw [hA c b, hA a c, hA g b, hA a g]
  linear_combination (A a b * A g b * A a g * A a c * A a c) * hI c b +
    (A a b * A g b * A a g * A c b) * hI a c

theorem hom_022413 : hom (k := 7) A [(0,2),(2,4),(1,3)] = ∑ a, deg A a * (A^3) a a := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_2, tuple_3, tuple_4, ite_and, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => ?_
  rw [deg, pow_three_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
  rw [hA a b]
  linear_combination ((A a b ^ 2 + A a b + 1) * A a f * A f g * A g a) * hI a b

theorem hom_022435 : hom (k := 7) A [(0,2),(2,4),(3,5)] = ∑ a, deg A a * (A^3) a a := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_2, tuple_3, tuple_4, tuple_5, ite_and, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => ?_
  rw [deg, pow_three_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => sum_congr rfl fun g _ => ?_
  rw [hA a b, hA a d]
  linear_combination (A a d ^ 3 * A d g * A g a) * hI a b +
    (A a b * (A a d + 1) * A d g * A g a) * hI a d

theorem hom_022436 : hom (k := 7) A [(0,2),(2,4),(3,6)] = ∑ a, deg A a * (A^3) a a := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_2, tuple_3, tuple_4, tuple_6, ite_and, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => ?_
  rw [deg, pow_three_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => sum_congr rfl fun f _ => ?_
  rw [hA a b, hA a d, hA d f, hA f a]
  linear_combination (A a d ^ 3 * A d f * A f a) * hI a b +
    (A a b * (A a d + 1) * A d f * A f a) * hI a d

theorem hom_031526 : hom (k := 7) A [(0,3),(1,5),(2,6)] = ∑ a, ∑ b, A a b * (A^2) a b ^ 2 := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_2, tuple_3, tuple_5, tuple_6, ite_and,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [pow_two ((A^2) a b), pow_two_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun e _ => ?_
  rw [hA c b, hA a c]
  linear_combination (A a b * A e b * A a e * A a c * A a c) * hI c b +
    (A a b * A e b * A a e * A c b) * hI a c

theorem hom_02241335 : hom (k := 7) A [(0,2),(2,4),(1,3),(3,5)] = trace (A^3) := by
  rw [hom_eq, trace_three]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_2, tuple_3, tuple_4, tuple_5, ite_and,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun g _ => ?_
  rw [hA a b]
  linear_combination ((A a b ^ 3 + A a b ^ 2 + A a b + 1) * A b g * A g a) * hI a b

theorem hom_02251346 : hom (k := 7) A [(0,2),(2,5),(1,3),(4,6)] = trace (A^3) := by
  rw [hom_eq, trace_three]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_2, tuple_3, tuple_4, tuple_5, tuple_6, ite_and,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun e _ => ?_
  rw [hA a b, hA e a]
  linear_combination ((A a b + 1) * A b e * A e a ^ 3) * hI a b +
    (A a b * A b e * (A e a + 1)) * hI e a

theorem hom_02251436 : hom (k := 7) A [(0,2),(2,5),(1,4),(3,6)] = trace (A^3) := by
  rw [hom_eq, trace_three]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_2, tuple_3, tuple_4, tuple_5, tuple_6, ite_and,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  rw [hA a b, hA b d, hA d a]
  linear_combination ((A a b + 1) * A b d * A d a ^ 3) * hI a b +
    (A a b * A b d * (A d a + 1)) * hI d a

end

/-- Fourteen times the seven-cycle count of a simple host, in closed walks and degrees. -/
def closed (A : Mat V) (d : V → ℚ) : ℚ :=
  trace (A^7) - 7 * ∑ a, d a * (A^5) a a - 7 * ∑ a, (A^3) a a * (A^4) a a + 7 * trace (A^5)
    + 21 * ∑ a, ∑ b, A a b * (A^2) a b * (A^3) a b + 14 * ∑ a, d a ^ 2 * (A^3) a a
    + 7 * ∑ a, ∑ b, d a * A a b * d b * (A^2) a b + 7 * ∑ a, ∑ b, d a * A a b * (A^3) b b
    + 7 * ∑ a, ∑ b, A a b * (A^2) a b ^ 3 - 77 * ∑ a, d a * (A^3) a a
    - 28 * ∑ a, ∑ b, A a b * (A^2) a b ^ 2 + 56 * trace (A^3)

/-- The corrected seventh trace counts the seven-cycles of a simple undirected host. -/
theorem corrected (N : V → List V) (hn : ∀ a, a ∉ N a) (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) :
    closed (Four.adjacency N) (Four.degree N) / 14 = (Necklace.count 7 N : ℚ) := by
  have hA : ∀ a b, Four.adjacency N b a = Four.adjacency N a b := by
    intro a b
    simp only [Four.adjacency, adj, of_apply, List.mem_toFinset, hs a b]
  have hI : ∀ a b, Four.adjacency N a b * Four.adjacency N a b = Four.adjacency N a b := by
    intro a b
    simp only [Four.adjacency, adj, of_apply]
    split_ifs <;> norm_num
  have hd : Four.degree N = deg (Four.adjacency N) := funext fun a => (Four.row_sum N a).symm
  have h := CycleKernel.labeled_eq shapes table N hn hs
  simp only [shapes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [hom_nil, hom_02 _ hA hI, hom_03, hom_0213 _ hA hI, hom_0316 _ hA hI, hom_0224 _ hA hI,
    hom_0513 _ hA hI, hom_0514 _ hA hI, hom_0314 _ hA hI, hom_0315 _ hA, hom_023546 _ hA hI,
    hom_051326 _ hA hI, hom_031524 _ hA hI, hom_022413 _ hA hI, hom_022435 _ hA hI,
    hom_022436 _ hA hI, hom_031526 _ hA hI, hom_02241335 _ hA hI, hom_02251346 _ hA hI,
    hom_02251436 _ hA hI, Necklace.normalization (by decide : 3 ≤ 7) N hs] at h
  rw [Necklace.count_eq (by decide : 3 ≤ 7) N hs, hd, closed]
  push_cast at h
  linarith

end DyadicRank.Seven
