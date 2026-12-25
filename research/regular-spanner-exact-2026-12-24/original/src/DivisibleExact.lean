import CycleSeed
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
noncomputable section
theorem divisible_exact {k n:ℕ} (hr:n%(k+1)=0) :
    GoodSeed k n (n-n/(k+1)) ∧ ∀ e,GoodSeed k n e→n-n/(k+1)≤e := by
  let q:=n/(k+1)
  have hsize:(k+1)*q=n:=by
    have h:=Nat.div_add_mod n (k+1)
    dsimp [q]
    omega
  have hsize':q*(k+1)=n:=by rw [mul_comm]; exact hsize
  have hmul:q*(k+1)=q*k+q:=by rw [mul_add,mul_one]
  have he:q*k=n-q:=by omega
  have hseed:=goodSeed_many_stars k q
  constructor
  · rw [hsize',he] at hseed
    exact hseed
  · intro e h
    obtain ⟨A,Q,hs,hl,_,hql,hqd,_,hcov,hee⟩:=h
    have h:=graph_nonnegative_cost A Q hs hl hqd hql hcov
    rw [hee] at h
    omega
theorem k1_exact {n:ℕ} (hn:n%2=0) :
    GoodSeed 1 n (n/2) ∧ ∀ e,GoodSeed 1 n e→n/2≤e := by
  have h:=divisible_exact (k:=1) (n:=n) hn
  have he:n-n/2=n/2:=by omega
  simpa [he] using h
theorem k1_even {n e:ℕ} (h:GoodSeed 1 n e) : n%2=0 := by
  obtain ⟨A,Q,_,_,hqs,hql,hqd,_,_,_⟩:=h
  simpa using Q_regular_parity Q hqs hql hqd
#print axioms divisible_exact
#print axioms k1_exact
#print axioms k1_even
end
end ShapeReduction
