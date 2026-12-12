import EndpointTier25

namespace EndpointTier25Budget
open EndpointTier25 FiniteCountingProducts
open scoped BigOperators

def U : Finset State := {0,2,6}
def W : Finset State := {1,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24}

def rowMass (S : Finset State) (b : Bool) (p : State) : ℕ :=
  ∑ q ∈ S, matrix b p q

def mass (f : State → ℕ) (S : Finset State) : ℕ := ∑ q ∈ S, f q

def countRow (w : List Bool) (q : State) : ℕ := word matrix w start q

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem unmarked_rows : ∀ p b, rowMass U b p=(if p∈U then 1 else 0) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem waiting_rows : ∀ p b,
    rowMass W b p≤(if p∈W then 1 else 0)+(if p∈U then 1 else 0) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sink_rows : ∀ p b,
    matrix b p done≤(if p∈W then 1 else 0)+(if p=done then 1 else 0) := by decide +kernel

theorem update (w : List Bool) (b : Bool) (q : State) :
    countRow (w++[b]) q=∑ p, countRow w p*matrix b p q := by
  simp [countRow,word,Matrix.mul_apply]

theorem mass_update (w : List Bool) (b : Bool) (S : Finset State) :
    mass (countRow (w++[b])) S = ∑ p, countRow w p*rowMass S b p := by
  unfold mass rowMass
  simp_rw [update]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

theorem indicator_sum (f : State → ℕ) (S : Finset State) :
    (∑ p : State, f p*(if p∈S then 1 else 0)) = mass f S := by
  simp [mass,mul_ite]

theorem unmarked_update (w : List Bool) (b : Bool) :
    mass (countRow (w++[b])) U = mass (countRow w) U := by
  simp only [mass_update,unmarked_rows,indicator_sum]

theorem waiting_update (w : List Bool) (b : Bool) :
    mass (countRow (w++[b])) W ≤ mass (countRow w) W+mass (countRow w) U := by
  rw [mass_update]
  have h := Finset.sum_le_sum (fun p (_ : p∈(Finset.univ : Finset State)) =>
    Nat.mul_le_mul_left (countRow w p) (waiting_rows p b))
  simp only [Nat.mul_add,Finset.sum_add_distrib,indicator_sum] at h
  exact h

theorem sink_update (w : List Bool) (b : Bool) :
    countRow (w++[b]) done ≤ mass (countRow w) W+countRow w done := by
  rw [update]
  have h := Finset.sum_le_sum (fun p (_ : p∈(Finset.univ : Finset State)) =>
    Nat.mul_le_mul_left (countRow w p) (sink_rows p b))
  simp only [Nat.mul_add,Finset.sum_add_distrib,indicator_sum] at h
  have h' : (∑ p : State, countRow w p*(if p=done then 1 else 0)) = countRow w done := by
    simpa only [Finset.mem_singleton,mass,Finset.sum_singleton] using indicator_sum (countRow w) {done}
  rwa [h'] at h

theorem invariant (w : List Bool) :
    mass (countRow w) U=1 ∧ mass (countRow w) W≤w.length ∧
      countRow w done≤w.length.choose 2 := by
  induction w using List.reverseRecOn with
  | nil =>
    have h₁ : mass (countRow []) U=1 := by decide +kernel
    have h₂ : mass (countRow []) W=0 := by decide +kernel
    have h₃ : countRow [] done=0 := by decide +kernel
    simp [h₁,h₂,h₃]
  | append_singleton w b ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    rw [List.length_append,List.length_singleton]
    refine ⟨(unmarked_update w b).trans h₁,?_,?_⟩
    · exact (waiting_update w b).trans (by omega)
    · have hc : (w.length+1).choose 2=w.length.choose 2+w.length := by
        simpa [Nat.add_comm] using Nat.choose_succ_succ w.length 1
      rw [hc]
      exact (sink_update w b).trans (by omega)

theorem global_budget (w : List Bool) :
    word matrix w start done ≤ w.length.choose 2 := (invariant w).2.2

#print axioms global_budget
end EndpointTier25Budget
