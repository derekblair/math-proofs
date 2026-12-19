import MathProofs.DyadicRank.CycleKernel

/-! The six-cycle instance of the kernel method. A closed six-walk on a
loopless host has one of 41 loopless kernels, in 12 orbits under rotation and
reflection. A kernel decision checks the orbit identity on 12 canonical
labelings, one per orbit, and a certificate moves each loopless canonical labeling
onto one of them. Closed forms for the twelve kernel-restricted six-walk sums then
give the corrected six-cycle count of a simple host. -/
noncomputable section
namespace DyadicRank.Six
open Finset Matrix
open CycleKernel (hom holds deg pow_two_apply pow_three_apply pow_four_apply trace_three)
variable {V : Type}

/-- Orbit representatives as equations between positions, each with its
Möbius weight times the orbit size. -/
def shapes : CycleKernel.Shapes 6 :=
  [(1, []), (-6, [(0,2)]), (-3, [(0,3)]), (6, [(0,2),(1,3)]), (3, [(0,2),(3,5)]),
   (6, [(0,2),(1,4)]), (3, [(0,3),(1,4)]), (-1, [(0,3),(1,4),(2,5)]),
   (-3, [(0,2),(1,4),(3,5)]), (4, [(0,2),(2,4)]), (-12, [(0,2),(2,4),(1,3)]),
   (4, [(0,2),(2,4),(1,3),(3,5)])]

/-- One canonical labeling in each orbit of the loopless labelings. -/
def reps : List (List ℕ) :=
  [[0,1,0,1,0,1], [0,1,0,1,0,5], [0,1,0,1,4,5], [0,1,0,3,0,5], [0,1,0,3,1,3], [0,1,0,3,1,5],
   [0,1,0,3,4,3], [0,1,0,3,4,5], [0,1,2,0,1,2], [0,1,2,0,1,5], [0,1,2,0,4,5], [0,1,2,3,4,5]]

/-- For each loopless canonical labeling, a motion onto an entry of `reps` and its index. -/
def certs : List ((ZMod 6 × Bool) × ℕ) :=
  [((0,false),0), ((0,false),1), ((5,false),1), ((0,false),2), ((4,false),1), ((2,false),1),
   ((0,false),3), ((0,false),4), ((0,false),5), ((5,false),2), ((0,false),6), ((0,false),7),
   ((0,false),8), ((0,false),9), ((2,false),4), ((2,false),5), ((5,false),5), ((2,false),9),
   ((0,false),10), ((3,false),1), ((1,false),4), ((1,false),6), ((1,false),1), ((1,false),2),
   ((1,false),3), ((1,false),5), ((1,false),7), ((4,false),2), ((4,false),5), ((3,false),2),
   ((4,false),7), ((1,false),9), ((3,false),5), ((1,false),10), ((2,false),6), ((2,false),2),
   ((2,false),7), ((5,false),7), ((2,false),10), ((3,false),7), ((0,false),11)]

/-- The orbit identity on `reps`, and the certificate for the 41 loopless canonical labelings. -/
theorem table : CycleKernel.Table shapes reps certs := ⟨by decide +kernel, by decide +kernel⟩

theorem cases_six : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide

/-- Six vertices as a closed walk. -/
def tuple : (V × V × V × V × V × V) ≃ (ZMod 6 → V) where
  toFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3, x 4, x 5)
  left_inv _ := rfl
  right_inv x := by funext i; rcases cases_six i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-! The evaluations are stated as propositional rewrites, so that `simp`
also rewrites the `Decidable` instances of the kernel tests. -/
section
variable (a b c d e f : V)
theorem tuple_0 : tuple (a,b,c,d,e,f) 0 = a := rfl.trans rfl
theorem tuple_1 : tuple (a,b,c,d,e,f) 1 = b := rfl.trans rfl
theorem tuple_2 : tuple (a,b,c,d,e,f) 2 = c := rfl.trans rfl
theorem tuple_3 : tuple (a,b,c,d,e,f) 3 = d := rfl.trans rfl
theorem tuple_4 : tuple (a,b,c,d,e,f) 4 = e := rfl.trans rfl
theorem tuple_5 : tuple (a,b,c,d,e,f) 5 = f := rfl.trans rfl
end

theorem walk_tuple (A : Mat V) (a b c d e f : V) :
    CycleKernel.walk A (tuple (a,b,c,d,e,f)) = A a b * A b c * A c d * A d e * A e f * A f a := by
  show ∏ i : Fin 6, _ = _
  rw [Fin.prod_univ_six]
  rfl

variable [Fintype V] [DecidableEq V]

theorem hom_eq (A : Mat V) (cs : List (ZMod 6 × ZMod 6)) :
    hom A cs = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, if holds (tuple (a,b,c,d,e,f)) cs then
      A a b * A b c * A c d * A d e * A e f * A f a else 0 := by
  rw [CycleKernel.hom, ← tuple.sum_comp]
  simp only [Fintype.sum_prod_type, walk_tuple]

theorem trace_six (A : Mat V) : trace (A^6) = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
    A a b * (A b c * (A c d * (A d e * (A e f * A f a)))) := by
  rw [show A^6 = A * (A * (A * (A * (A * A)))) by simp only [pow_succ', pow_zero, mul_one]]
  simp only [trace, diag_apply, mul_apply, mul_sum]

section
variable (A : Mat V)

theorem hom_nil : hom (k := 6) A [] = trace (A^6) := by
  rw [hom_eq, trace_six]
  simp only [holds, List.all_nil, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
  ring

theorem hom_03 : hom (k := 6) A [(0,3)] = ∑ a, (A^3) a a ^ 2 := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq, tuple_0,
    tuple_3, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => ?_
  rw [sq, pow_three_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun f _ => ?_
  ring

variable (hA : ∀ a b, A b a = A a b) (hI : ∀ a b, A a b * A a b = A a b)
include hA hI

theorem hom_02 : hom (k := 6) A [(0,2)] = ∑ a, deg A a * (A^4) a a := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq, tuple_0,
    tuple_2, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => ?_
  rw [deg, pow_four_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun f _ => ?_
  rw [hA a b, hI a b]
  ring

theorem hom_0213 : hom (k := 6) A [(0,2),(1,3)] = trace (A^4) := by
  rw [hom_eq, Four.trace_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_2, tuple_3, ite_and, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun f _ => ?_
  rw [hA a b, hI a b, hI a b, Four.walk]
  ring

theorem hom_0235 : hom (k := 6) A [(0,2),(3,5)] = ∑ a, ∑ b, deg A a * A a b * deg A b := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_2, tuple_3, tuple_5, ite_and, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp only [deg, sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun d _ => sum_congr rfl fun b _ => sum_congr rfl fun e _ => ?_
  rw [hA a b, hA a d, hA d e]
  linear_combination (A a d * A a d * A d e * A d e) * hI a b +
    (A a b * A d e * A d e) * hI a d + (A a b * A a d) * hI d e

theorem hom_0214 : hom (k := 6) A [(0,2),(1,4)] = ∑ a, ∑ b, A a b * (A^2) a b ^ 2 := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_2, tuple_4, ite_and, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [pow_two ((A^2) a b), pow_two_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun d _ => sum_congr rfl fun f _ => ?_
  rw [hA a b, hI a b, hA f b, hA a f]
  ring

theorem hom_0314 : hom (k := 6) A [(0,3),(1,4)] = ∑ a, ∑ b, A a b * (A^2) a b ^ 2 := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_3, tuple_4, ite_and, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [pow_two ((A^2) a b), pow_two_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun f _ => ?_
  rw [hA c b, hA a c, hA f b, hA a f]
  linear_combination (A c b * A a c * A f b * A a f) * hI a b

omit hA in
theorem hom_031425 : hom (k := 6) A [(0,3),(1,4),(2,5)] = trace (A^3) := by
  rw [hom_eq, trace_three]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_2, tuple_3, tuple_4, tuple_5, ite_and,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  linear_combination (A b c * A b c * A c a * A c a) * hI a b +
    (A a b * A c a * A c a) * hI b c + (A a b * A b c) * hI c a

theorem hom_021435 : hom (k := 6) A [(0,2),(1,4),(3,5)] = trace (A^3) := by
  rw [hom_eq, trace_three]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_2, tuple_3, tuple_4, tuple_5, ite_and,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  rw [hA a b, hA b d, hA d a]
  linear_combination (A b d * A b d * A d a * A d a) * hI a b +
    (A a b * A d a * A d a) * hI b d + (A a b * A b d) * hI d a

theorem hom_0224 : hom (k := 6) A [(0,2),(2,4)] = ∑ a, deg A a ^ 3 := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_2, tuple_4, ite_and, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => ?_
  rw [pow_three, deg]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => sum_congr rfl fun f _ => ?_
  rw [hA a b, hA a d, hA a f]
  linear_combination (A a d * A a d * A a f * A a f) * hI a b +
    (A a b * A a f * A a f) * hI a d + (A a b * A a d) * hI a f

theorem hom_022413 : hom (k := 6) A [(0,2),(2,4),(1,3)] = ∑ a, deg A a ^ 2 := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_2, tuple_3, tuple_4, ite_and, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => ?_
  rw [sq, deg]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun f _ => ?_
  rw [hA a b, hA a f]
  linear_combination ((A a b ^ 2 + A a b + 1) * A a f ^ 2) * hI a b + A a b * hI a f

theorem hom_02241335 : hom (k := 6) A [(0,2),(2,4),(1,3),(3,5)] = ∑ a, deg A a := by
  rw [hom_eq]
  simp only [holds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, tuple_0, tuple_1, tuple_2, tuple_3, tuple_4, tuple_5, ite_and,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  refine sum_congr rfl fun a _ => ?_
  rw [deg]
  refine sum_congr rfl fun b _ => ?_
  rw [hA a b]
  linear_combination (A a b ^ 4 + A a b ^ 3 + A a b ^ 2 + A a b + 1) * hI a b

end

/-- Twelve times the six-cycle count of a simple host, in closed walks and degrees. -/
def closed (A : Mat V) (d : V → ℚ) : ℚ :=
  trace (A^6) - 6 * ∑ a, d a * (A^4) a a - 3 * ∑ a, (A^3) a a ^ 2
    + 9 * ∑ a, ∑ b, A a b * (A^2) a b ^ 2 + 6 * trace (A^4) - 4 * trace (A^3)
    + 4 * ∑ a, d a ^ 3 + 3 * ∑ a, ∑ b, d a * A a b * d b - 12 * ∑ a, d a ^ 2 + 4 * ∑ a, d a

/-- The corrected sixth trace counts the six-cycles of a simple undirected host. -/
theorem corrected (N : V → List V) (hn : ∀ a, a ∉ N a) (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) :
    closed (Four.adjacency N) (Four.degree N) / 12 = (Necklace.count 6 N : ℚ) := by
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
  rw [hom_nil, hom_02 _ hA hI, hom_03, hom_0213 _ hA hI, hom_0235 _ hA hI, hom_0214 _ hA hI,
    hom_0314 _ hA hI, hom_031425 _ hI, hom_021435 _ hA hI, hom_0224 _ hA hI,
    hom_022413 _ hA hI, hom_02241335 _ hA hI,
    Necklace.normalization (by decide : 3 ≤ 6) N hs] at h
  rw [Necklace.count_eq (by decide : 3 ≤ 6) N hs, hd, closed]
  push_cast at h
  linarith

end DyadicRank.Six
