import GraphBase

namespace GraphClassRows
def weightedRhs (rs : List WeightedRow) : ℤ := (rs.map (fun r=>r.1*r.2.2)).sum
def weightedLhs (rs : List WeightedRow) (f : ℕ→ℤ) : ℤ := (rs.map (fun r=>r.1*sparseEval f r.2.1)).sum
theorem weightedRhsAppend (a b : List WeightedRow) :
    weightedRhs (a++b)=weightedRhs a+weightedRhs b := by
  simp [weightedRhs,List.sum_append]
theorem weightedLhsUpper (rs : List WeightedRow) (f : ℕ→ℤ)
    (h : ∀ r∈rs,0≤r.1 ∧ sparseEval f r.2.1≤r.2.2) :
    weightedLhs rs f≤weightedRhs rs := by
  induction rs with
  | nil => simp [weightedLhs,weightedRhs]
  | cons r rs ih =>
    have hr := h r (by simp)
    have htail : ∀ u∈rs,0≤u.1 ∧ sparseEval f u.2.1≤u.2.2 := fun u hu=>h u (by simp [hu])
    change r.1*sparseEval f r.2.1+weightedLhs rs f≤r.1*r.2.2+weightedRhs rs
    exact add_le_add (mul_le_mul_of_nonneg_left hr.2 hr.1) (ih htail)
theorem weightedLhsAsSum (n : ℕ) (rs : List WeightedRow) (f : ℕ→ℤ)
    (h : ∀ r∈rs,∀ t∈r.2.1,t.1<n) :
    weightedLhs rs f=∑ j:Fin n,weightedCoeff rs j.val*f j.val := by
  induction rs with
  | nil => simp [weightedLhs,weightedCoeff]
  | cons r rs ih =>
    have hr := h r (by simp)
    have htail : ∀ u∈rs,∀ t∈u.2.1,t.1<n := fun u hu=>h u (by simp [hu])
    change r.1*sparseEval f r.2.1+weightedLhs rs f=∑ j:Fin n,(r.1*rowCoef r.2.1 j.val+weightedCoeff rs j.val)*f j.val
    rw [sparseEvalAsSum n _ f hr,ih htail]
    simp_rw [Finset.mul_sum,add_mul,Finset.sum_add_distrib,mul_assoc]
theorem weightedDenseIndex (n : ℕ) (rs : List WeightedRow) (h : weightedCheck n rs=true)
    (j : Fin n) :
    ((weightedDense 0 n rs)[j.val]?).getD 0=weightedCoeff rs j.val := by
  have hs := weightedCheckSound n rs h
  rw [weightedDenseSound 0 n rs (fun r hr=>(hs r hr).2.1) (fun r hr t ht=>Nat.zero_le _)]
  simp [j.isLt]
theorem weightedDenseNoFeasible (n : ℕ) (rs : List WeightedRow) (B : List ℤ) (f : ℕ→ℤ)
    (h : weightedCheck n rs=true)
    (hRows : ∀ r∈rs,sparseEval f r.2.1≤r.2.2)
    (hBox : ∀ j : Fin n,0≤f j.val ∧ f j.val≤(B[j.val]?).getD 0)
    (hGap : weightedRhs rs < ∑ j : Fin n,min (((weightedDense 0 n rs)[j.val]?).getD 0) 0*((B[j.val]?).getD 0)) : False := by
  have hs := weightedCheckSound n rs h
  have hu := weightedLhsUpper rs f (fun r hr=>⟨(hs r hr).1,hRows r hr⟩)
  rw [weightedLhsAsSum n rs f (fun r hr=>(hs r hr).2.2)] at hu
  simp_rw [weightedDenseIndex n rs h] at hGap
  have hl := sparseBoxLower (fun j:Fin n=>weightedCoeff rs j.val) (fun j=>(B[j.val]?).getD 0) (fun j=>f j.val) hBox
  omega
#print axioms weightedRhsAppend
#print axioms weightedLhsUpper
#print axioms weightedLhsAsSum
#print axioms weightedDenseIndex
#print axioms weightedDenseNoFeasible
end GraphClassRows

namespace GraphClassRows
theorem zipSumFin (n : ℕ) (a b : List ℤ) (g : ℤ→ℤ→ℤ)
    (ha : a.length=n) (hb : b.length=n) :
    (List.zipWith g a b).sum=∑ j:Fin n,g ((a[j.val]?).getD 0) ((b[j.val]?).getD 0) := by
  induction n generalizing a b with
  | zero =>
    have ha' : a=[] := List.length_eq_zero_iff.mp ha
    have hb' : b=[] := List.length_eq_zero_iff.mp hb
    subst a b
    simp
  | succ n ih =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        have hx : xs.length=n := by simpa using ha
        have hy : ys.length=n := by simpa using hb
        rw [Fin.sum_univ_succ]
        simp only [List.zipWith_cons_cons,List.sum_cons,Fin.val_zero,List.getElem?_cons_zero,Option.getD_some,Fin.val_succ,List.getElem?_cons_succ]
        rw [ih xs ys hx hy]
theorem denseLength (s n : ℕ) (rs : List WeightedRow) (h : weightedCheck (s+n) rs=true)
    (hs : ∀ r∈rs,∀ t∈r.2.1,s≤t.1) : (weightedDense s n rs).length=n := by
  rw [weightedDenseSound s n rs (fun r hr=>(weightedCheckSound (s+n) rs h r hr).2.1) hs]
  simp
theorem weightedDenseNoFeasibleZip (n : ℕ) (rs : List WeightedRow) (B : List ℤ) (f : ℕ→ℤ)
    (h : weightedCheck n rs=true) (hb : B.length=n)
    (hRows : ∀ r∈rs,sparseEval f r.2.1≤r.2.2)
    (hBox : ∀ j : Fin n,0≤f j.val ∧ f j.val≤(B[j.val]?).getD 0)
    (hGap : weightedRhs rs < (List.zipWith (fun c b=>min c 0*b) (weightedDense 0 n rs) B).sum) : False := by
  have hd : (weightedDense 0 n rs).length=n := denseLength 0 n rs (by simpa using h) (fun _ _ _ _=>Nat.zero_le _)
  rw [zipSumFin n _ B _ hd hb] at hGap
  exact weightedDenseNoFeasible n rs B f h hRows hBox hGap
#print axioms zipSumFin
#print axioms denseLength
#print axioms weightedDenseNoFeasibleZip
end GraphClassRows

namespace GraphClassRows
theorem weightedCheckAppend (n : ℕ) (a b : List WeightedRow) :
    weightedCheck n (a++b)=(weightedCheck n a && weightedCheck n b) := by
  exact List.all_append
theorem weightedDenseAppendChecked (n : ℕ) (a b : List WeightedRow)
    (ha : weightedCheck n a=true) (hb : weightedCheck n b=true) :
    weightedDense 0 n (a++b)=List.zipWith (·+·) (weightedDense 0 n a) (weightedDense 0 n b) := by
  apply weightedDenseAppend
  · intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact (weightedCheckSound n a ha r h).2.1
    · exact (weightedCheckSound n b hb r h).2.1
  · exact fun r hr t ht=>Nat.zero_le _
theorem weightedRowsAppend (a b : List WeightedRow) (f : ℕ→ℤ)
    (ha : ∀ r∈a,sparseEval f r.2.1≤r.2.2)
    (hb : ∀ r∈b,sparseEval f r.2.1≤r.2.2) :
    ∀ r∈a++b,sparseEval f r.2.1≤r.2.2 := by
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · exact ha r h
  · exact hb r h
#print axioms weightedCheckAppend
#print axioms weightedDenseAppendChecked
#print axioms weightedRowsAppend
end GraphClassRows
