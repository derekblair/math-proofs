import CircuitRoutingChart

namespace PrescribedCoverAlgebra

def successor {n : Nat} (hn : 0<n) (j : Fin n) : Fin n :=
  ⟨if j.val+1=n then 0 else j.val+1,by
    by_cases h : j.val+1=n
    · simpa only [if_pos h] using hn
    · simp only [if_neg h]; have := j.isLt; omega⟩

theorem pred_succ {n : Nat} (hn : 0<n) (j : Fin n) :
    predecessor hn (successor hn j)=j := by
  apply Fin.ext
  by_cases h : j.val+1=n
  · simp [predecessor,successor,h]
    omega
  · have ne : j.val+1≠0 := by omega
    simp [predecessor,successor,h,ne]

theorem succ_pred {n : Nat} (hn : 0<n) (j : Fin n) :
    successor hn (predecessor hn j)=j := by
  apply Fin.ext
  by_cases h : j.val=0
  · have eq : n-1+1=n := by omega
    simp [predecessor,successor,h,eq]
  · have eq : j.val-1+1=j.val := by omega
    have ne : j.val≠n := by have := j.isLt; omega
    simp [predecessor,successor,h,eq,ne]

theorem succ_not_self {n : Nat} (hn : 0<n) (hn₂ : 2≤n) (j : Fin n) :
    successor hn j≠j := by
  intro e
  have hv := congrArg Fin.val e
  change (if j.val+1=n then 0 else j.val+1)=j.val at hv
  by_cases h : j.val+1=n <;> simp [h] at hv <;> omega

theorem succ_twice_not_self {n : Nat} (hn : 0<n) (hn₃ : 3≤n) (j : Fin n) :
    successor hn (successor hn j)≠j := by
  intro e
  have hv := congrArg Fin.val e
  by_cases h : j.val+1=n
  · have hn' : 1≠n := by omega
    simp [successor,h,hn'] at hv
    omega
  · by_cases h' : j.val+2=n <;> simp [successor,h,h',Nat.add_assoc] at hv <;> omega

theorem pred_not_self {n : Nat} (hn : 0<n) (hn₂ : 2≤n) (j : Fin n) :
    predecessor hn j≠j := by
  intro e
  have h := congrArg (successor hn) e
  rw [succ_pred] at h
  exact succ_not_self hn hn₂ j h.symm

#print axioms pred_succ
#print axioms succ_pred
#print axioms succ_twice_not_self
end PrescribedCoverAlgebra
