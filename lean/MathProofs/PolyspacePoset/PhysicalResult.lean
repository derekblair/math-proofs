import MathProofs.PolyspacePoset.AnswerBits

/-! The first result measures all transitions other than the
construction of a serialized prefix tree. The second includes
construction under an explicit finite-device hypothesis. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

variable {n : ℕ} {d : Device} {budget : ℕ → ℕ}

def execution (n : ℕ) (x : Fin (n*n) → Bool) (t : ℕ) :=
  (runtime n).step^[t] (bare n x)

theorem interpreter :
    Poly rawRate ∧ Poly allBits ∧ Poly sourceBound ∧
    Poly (fun n => taskBits n (dataLimit n)) ∧ ∀ (n : ℕ)
    [PartialOrder (Point (shape n))] [DecidableLT (Point (shape n))]
    (x : Fin (n*n) → Bool), Reads false (inputBits n x) (shape n) →
    ∃ (t : ℕ) (r : Strip), execution n x t = .run (ready [] r) ∧
      answers n r ∧ (t : ℚ) ≤ rawRate n*(24889/10000 : ℚ)^n ∧
      (∀ i ≤ t, stateBits (execution n x i) ≤ allBits n) ∧
      ∀ i < t, ∀ q, requestOf (execution n x i) = some q →
        (producer n).valid q ∧ q.length ≤ taskBits n (dataLimit n) ∧
          (sourceFor n q).length ≤ sourceBound n := by
  refine ⟨raw_poly,all_poly,source_poly,task_poly,?_⟩
  intro n _ _ x pm
  obtain ⟨_,r,a,b,t,h,e,l,g⟩ := bare_run n x pm
  refine ⟨t,r,e,extract_answers a,le_trans (by exact_mod_cast h) b,l,?_⟩
  intro i hi q hq
  have ok := g i hi q hq
  have cap : n*n+rootSize n ≤ dataLimit n := by unfold dataLimit; omega
  exact ⟨ok,(port_sizes (p := shape n) cap ok).1,source_size ok⟩

def fixedRun (d : Device) (n : ℕ) (x : Fin (n*n) → Bool) (t : ℕ) :=
  linkedStep^[t] (Linked.live (d := d) (dimension n) (bare n x))

theorem uniform_of_generator (g : Generates d budget) :
    Poly (linkedRate budget) ∧ Poly (linkedSpace d budget) ∧ ∀ (n : ℕ)
    [PartialOrder (Point (shape n))] [DecidableLT (Point (shape n))]
    (x : Fin (n*n) → Bool), Reads false (inputBits n x) (shape n) →
    ∃ (t : ℕ) (r : Strip), fixedRun d n x t = .live (dimension n) (.run (ready [] r)) ∧
      answers n r ∧
      (t : ℚ) ≤ linkedRate budget n*(24889/10000 : ℚ)^n ∧
      ∀ i ≤ t, linkedBits (fixedRun d n x i) ≤ linkedSpace d budget n := by
  refine ⟨link_rate_poly g.1,linked_poly d g.1,?_⟩
  intro n _ _ x pm
  obtain ⟨u,r,a,b,h⟩ := bare_run n x pm
  obtain ⟨t,ht,e,l,_⟩ := h.lift (Linked.live (dimension n)) live_fits (link_step g)
  refine ⟨t,r,e,extract_answers a,?_,l⟩
  calc
    _ ≤ (u : ℚ)*(budget n+2) := by exact_mod_cast ht
    _ ≤ rawRate n*(24889/10000 : ℚ)^n*(budget n+2) :=
      mul_le_mul_of_nonneg_right b (by positivity)
    _ = _ := by unfold linkedRate; push_cast; rw [mul_right_comm]

end PolyspacePoset.Store.Physical
