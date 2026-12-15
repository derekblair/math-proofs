import MathProofs.PrototypeMotifs.Products
import MathProofs.PrototypeMotifs.Promise

/-! A directed incidence is a prototype entry plus at most one signed
correction. The roles themselves are unrestricted host labels. -/
namespace PrototypeMotifs
open Finset
noncomputable section
variable {V I : Type} [LinearOrder V] {n : ℕ}

def choices (s : Finset I) (f : I → Term V n) : Poly V n := s.toList.map f

theorem eval_choices (y : Fin n → V) (s : Finset I) (f : I → Term V n) :
    evalP y (choices s f) = ∑ i ∈ s, evalT y (f i) := by
  simp [evalP,choices,Function.comp_def]

omit [LinearOrder V] in
theorem small_choices {A : Fields V} {k : ℕ} {s : Finset I} (f : I → Term V n)
    (c : s.card ≤ k) (h : ∀ i, (f i).length ≤ k ∧ Fits A 1 (f i)) :
    Short A k (choices s f) := by
  refine ⟨by simpa [choices] using c,?_⟩
  intro t a
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
  exact h i

namespace Host
variable [Fintype V] (G : Host V) (k r : ℕ) (b : Bool)

def base (i j : Fin n) (a : V) : Term V n :=
  [.localW i (fun x => test (x ∈ G.shore b ∧ G.rep k r b x = a)),
   .localW j (fun y => test (y ∈ G.adj a))]

def addr (s : ℕ) (x : V) := readAt (G.edits k r b x) x s

def sign (x y : V) : ℤ :=
  if y ∈ G.edits k r b x then (if y ∈ G.adj x then 1 else -1) else 0

def corr (i j : Fin n) (s : ℕ) : Term V n :=
  [.localW i (fun x => G.sign k r b x (G.addr k r b s x)),
   .same i j (G.addr k r b s) id]

def direct (i j : Fin n) :=
  choices (G.reps k r b) (G.base k r b i j) ++ choices (range (2*r)) (G.corr k r b i j)

theorem base_sum (p : (G.reps k r b).card ≤ k) (i j : Fin n) (z : Fin n → V) :
    evalP z (choices (G.reps k r b) (G.base k r b i j)) =
      test (z i ∈ G.shore b ∧ z j ∈ G.adj (G.rep k r b (z i))) := by
  rw [eval_choices]
  by_cases a : z i ∈ G.shore b
  · rw [sum_eq_single_of_mem _ (G.assigned k r b p a)]
    · simp [base,Gate.val,test,a,evalT,-in_shore]
    · intro y _ e
      simp [base,Gate.val,test,Ne.symm e,evalT]
  · simp [base,Gate.val,test,a,evalT,-in_shore]

theorem corr_val (p : (G.reps k r b).card ≤ k) (i j : Fin n) (z : Fin n → V) (s : ℕ) :
    evalT z (G.corr k r b i j s) =
      if slot (G.edits k r b (z i)) (z j) = s then G.sign k r b (z i) (z j) else 0 := by
  have v : z i ∉ G.edits k r b (z i) := by
    by_cases a : z i ∈ G.shore b
    · exact fun h => G.other k r b p _ _ h a
    · simp [edits,errors,a]
  simp only [corr,consT,Gate.val,id_eq]
  by_cases h : z j ∈ G.edits k r b (z i)
  · have t : G.addr k r b s (z i) = z j ↔ slot (G.edits k r b (z i)) (z j) = s := by
      constructor
      · intro e
        rcases readAt_mem (G.edits k r b (z i)) (z i) s with a|a
        · exact (v (Eq.mp (congrArg (fun y => y ∈ G.edits k r b (z i)) (e.symm.trans a)) h)).elim
        · rw [← e]; exact a.2
      · intro e
        rw [← e]; exact readAt_slot h _
    by_cases e : G.addr k r b s (z i) = z j
    · simp [test,e,t.mp e,evalT]
    · simp [test,e,mt t.mpr e]
  · by_cases e : G.addr k r b s (z i) = z j <;> simp [sign,h,e,test]

theorem corr_sum (p : (G.reps k r b).card ≤ k) (i j : Fin n) (z : Fin n → V) :
    evalP z (choices (range (2*r)) (G.corr k r b i j)) = G.sign k r b (z i) (z j) := by
  rw [eval_choices]
  simp only [G.corr_val k r b p,sum_ite_eq]
  by_cases h : z j ∈ G.edits k r b (z i)
  · exact ite_eq_left (mem_range.mpr ((slot_lt h).trans_le (G.edits_small k r b _)))
  · simp [sign,h]

theorem direct_val (p : (G.reps k r b).card ≤ k) (i j : Fin n) (z : Fin n → V) :
    evalP z (G.direct k r b i j) = test (z i ∈ G.shore b ∧ z j ∈ G.adj (z i)) := by
  rw [direct,appP,G.base_sum k r b p,G.corr_sum k r b p]
  by_cases a : z i ∈ G.shore b <;> by_cases t : z j ∈ G.adj (z i) <;>
    by_cases u : z j ∈ G.adj (G.rep k r b (z i)) <;> simp [sign,edits,errors,test,a,t,u,delta]

theorem addr_reads (s : ℕ) : Reads (G.fields k r b) (G.addr k r b s) := by
  intro x
  rcases readAt_mem (G.edits k r b x) x s with h|h
  · rw [addr,h]; exact G.self k r b x
  · exact mem_insert_of_mem h.1

theorem direct_short (p : (G.reps k r b).card ≤ k) (i j : Fin n) :
    Short (G.fields k r b) (k+2+(2*r+2)) (G.direct k r b i j) := by
  apply Short.add
  · apply small_choices _ (p.trans (Nat.le_add_right _ _))
    intro a
    simp [base,Fits,Gate.OK]
  · apply small_choices _ (by simp)
    intro s
    have h : ∀ x y, (G.sign k r b x y).natAbs ≤ 1 := by
      intro x y
      unfold sign; split_ifs <;> decide
    have g : Reads (G.fields k r b) id := G.self k r b
    simp [corr,Fits,Gate.OK,h,g,G.addr_reads]

end Host
end
end PrototypeMotifs
