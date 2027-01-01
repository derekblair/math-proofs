import HasseEdgeWriteSplit

/-! Numerical samples of the ordinary writer. Each triple is the sum
over six consecutive columns and all 168 rows at w = 0, 1, 2. Each
component is checked against ordinaryTicks with its original tests. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Write
set_option maxRecDepth 8000

private def samples : List (ℕ × ℕ × ℕ) :=
  [(103503, 108543, 113583), (109809, 116265, 122841),
   (112899, 119355, 125931), (116121, 122577, 129153),
   (119445, 125901, 132477), (122841, 129297, 135873),
   (127413, 133869, 140445), (110835, 117531, 124395),
   (117099, 125211, 133611), (120219, 128331, 136731),
   (123471, 131583, 139983), (126825, 134937, 143337),
   (131367, 139479, 147879), (114189, 120885, 127749),
   (120423, 128535, 136935), (123573, 131685, 140085),
   (126855, 134967, 143367), (131337, 139449, 147849),
   (117561, 124257, 131121), (123777, 131889, 140289),
   (126957, 135069, 143469), (131349, 139461, 147861),
   (120951, 127647, 134511), (127161, 135273, 143673),
   (131433, 139545, 147945), (124359, 131055, 137919),
   (131619, 139731, 148131), (128811, 135507, 142371)]

private def sample (w : Fin 3) (b : Fin 28) :=
  let t := samples.getD b.val (0,0,0)
  if w.val = 0 then t.1 else if w.val = 1 then t.2.1 else t.2.2

private def sizeIndex : Fin (28*6) ≃ Address where
  toFun i := ⟨i.val, i.isLt.trans_eq edge_order.symm⟩
  invFun p := ⟨p.val, p.isLt.trans_eq edge_order⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def index : Fin 28 × Fin 6 ≃ Address :=
  (finProdFinEquiv : Fin 28 × Fin 6 ≃ Fin (28*6)).trans sizeIndex

private def batch (w : Fin 3) (b : Fin 28) :=
  (List.ofFn fun k : Fin 6 => (List.ofFn (ordinary w.val (index (b,k)))).sum).sum

private def block (u : Fin 7) (v : Fin 4) : Fin 28 := ⟨4*u.val+v.val, by omega⟩

set_option maxHeartbeats 24000000
private theorem group0 (w : Fin 3) (v : Fin 4) :
    batch w (block 0 v) = sample w (block 0 v) := by
  fin_cases w <;> fin_cases v <;> decide +kernel

private theorem group1 (w : Fin 3) (v : Fin 4) :
    batch w (block 1 v) = sample w (block 1 v) := by
  fin_cases w <;> fin_cases v <;> decide +kernel

private theorem group2 (w : Fin 3) (v : Fin 4) :
    batch w (block 2 v) = sample w (block 2 v) := by
  fin_cases w <;> fin_cases v <;> decide +kernel

private theorem group3 (w : Fin 3) (v : Fin 4) :
    batch w (block 3 v) = sample w (block 3 v) := by
  fin_cases w <;> fin_cases v <;> decide +kernel

private theorem group4 (w : Fin 3) (v : Fin 4) :
    batch w (block 4 v) = sample w (block 4 v) := by
  fin_cases w <;> fin_cases v <;> decide +kernel

private theorem group5 (w : Fin 3) (v : Fin 4) :
    batch w (block 5 v) = sample w (block 5 v) := by
  fin_cases w <;> fin_cases v <;> decide +kernel

private theorem group6 (w : Fin 3) (v : Fin 4) :
    batch w (block 6 v) = sample w (block 6 v) := by
  fin_cases w <;> fin_cases v <;> decide +kernel

set_option maxHeartbeats 2400000
private theorem checked (w : Fin 3) (b : Fin 28) : batch w b = sample w b := by
  have groups (u : Fin 7) (v : Fin 4) : batch w (block u v) = sample w (block u v) := by
    fin_cases u
    · exact group0 w v
    · exact group1 w v
    · exact group2 w v
    · exact group3 w v
    · exact group4 w v
    · exact group5 w v
    · exact group6 w v
  let u : Fin 7 := ⟨b.val/4, by omega⟩
  let v : Fin 4 := ⟨b.val%4, by omega⟩
  have h : block u v = b := by
    apply Fin.ext
    change 4*(b.val/4) + b.val%4 = b.val
    omega
  have e := groups u v
  rwa [h] at e

private theorem total (w : Fin 3) :
    (∑ p, ∑ q, ordinary w.val p q) = (List.ofFn (sample w)).sum := by
  rw [← Equiv.sum_comp index (fun p => ∑ q, ordinary w.val p q),
    Fintype.sum_prod_type, List.sum_ofFn]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← checked w b]
  simp only [batch, List.sum_ofFn]

theorem ordinary_samples :
    (∑ p, ∑ q, ordinary 0 p q) = 3422202 ∧
    (∑ p, ∑ q, ordinary 1 p q) = 3627834 ∧
    (∑ p, ∑ q, ordinary 2 p q) = 3839514 := by
  exact ⟨(total 0).trans (by decide +kernel), (total 1).trans (by decide +kernel),
    (total 2).trans (by decide +kernel)⟩

end HasseCounting.Stack.SampleSweep.Segment.Write
