import MathProofs.PolyspacePoset.PassCode

/-! Each independent pass places one result word in the histogram.
The final scan can read this dense vector directly. -/
namespace PolyspacePoset.Store
open Machine Serial Finset

variable {n a w t : ℕ} {p : Machine.Matrix n} {m : Memory}

theorem vector_scaled {α : Type} (pos : 0 < w) (xs : List α)
    {f : α → Segment} {g : α → Word n}
    (h : ∀ i ∈ xs, Costs m a w (f i) (g i) t) :
    Scaled m a w (vectorWords n f xs) (xs.flatMap (fun j => bits (g j))) (1+xs.length*t) := by
  induction xs with
  | nil => exact ((written []).scale pos).more (by simp)
  | cons x xs ih =>
    have r := (h x List.mem_cons_self).cat (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
      (bits_length _)
    exact r.more (by rw [List.length_cons,Nat.succ_mul xs.length]; omega)

theorem locate_slot (g : ℕ → Line n) {j : ℕ} (hj : j < n+1) :
    (locate natural (collect (List.range (n+1)) g).out j).out = (g j).out := by
  let f := fun i => (⟨(g i).out,unit⟩ : Wire n)
  have eq : ((collect (List.range (n+1)) g).out : Multiset (ℕ × Word n)) =
      (write (range (n+1)) f).out := by
    simp only [collect,write,Multiset.map_map,List.map_map]
    rw [← show (List.range (n+1) : Multiset ℕ) = (range (n+1)).val from enumerate_range _,
      Multiset.map_coe]
    rfl
  have h : (locate natural (collect (List.range (n+1)) g).out j).out =
      (fetch (n := n) (collect (List.range (n+1)) g).out j).out := (locate_sim ..).1
  rw [h,eq,fetch_write (mem_range.mpr hj)]

def indicator (n j b : ℕ) := if same (n-1-b) j then 1 else 0

def histogramCode (p : Machine.Matrix n) :=
  vectorWords n (fun j => passCode p (indicator n j)) (List.range (n+1))

def histogramFee (n : ℕ) := 1+(n+1)*passFee n

theorem histogram_poly : Poly histogramFee :=
  (Poly.const 1).add ((Poly.var.add (.const 1)).mul pass_poly)

variable [PartialOrder (Point p)] [DecidableLT (Point p)]

variable (p) in
def bins := (allBins n (labels p) (numbered p)).out

theorem histogram_ok (pm : Reads false m p) (db : n*n ≤ a) :
    let r := run (histogramCode p a) m
    BinsAt r.mem a (bins p) ∧ r.ticks ≤ histogramFee n * totalWork (numbered p) ∧
      r.top ≤ a+histogramFee n := by
  let g := fun j => passFile n (labels p) (numbered p) (indicator n j)
  have h := vector_scaled (work_pos (numbered p)) (List.range (n+1))
    (g := fun j => (g j).out) (f := fun j => passCode p (indicator n j))
    (fun j _ => pass_ok pm db _)
  rw [List.length_range] at h
  have e := h.start
  refine ⟨?_,e.steps,e.extent⟩
  intro j hj
  have s := vector_slot (List.range (n+1)) (fun i => (g i).out) e.out (j := j) (by simpa using hj)
  rw [List.getElem_range] at s
  change Holds _ _ (bits (locate natural (collect (List.range (n+1)) g).out j).out)
  rwa [locate_slot g hj]

variable (p) in
theorem result_eq : (readout (bins p)).out =
    ((extensions (numbered p).toFinset).card,minimumJumps (numbered p)) := by
  have size : (numbered p).length = n := by simp [numbered]
  have h : (readout (bins p)).out = (solve (labels p) (numbered p)).out :=
    congrArg (fun k => (readout (allBins k (labels p) (numbered p)).out).out) size.symm
  exact h.trans ((solve_sim (labels p) (numbered_nodup p)).1.trans (run_correct (numbered p)))

end PolyspacePoset.Store
