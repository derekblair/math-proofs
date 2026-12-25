import AnchorTag
open Finset Classical GraphClassRows WindowStructure SeedTwoHub
namespace ShapeReduction
variable {n:ℕ}
theorem fin_interval_count (lo hi:ℕ) (hh:hi≤n) :
    ((univ:Finset (Fin n)).filter (fun x=>lo≤x.val∧x.val<hi)).card=hi-lo := by
  classical
  have h:((univ:Finset (Fin (hi-lo))).card)=((univ:Finset (Fin n)).filter (fun x=>lo≤x.val∧x.val<hi)).card:=by
    apply card_bij (fun x _=>⟨lo+x.val,by have hx:=x.isLt; omega⟩)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,by have hh:=x.isLt; change lo≤lo+x.val∧lo+x.val<hi; omega⟩
    · intro x _ y _ h
      apply Fin.ext
      have hh:=congrArg Fin.val h
      change lo+x.val=lo+y.val at hh
      omega
    · intro y hy
      obtain ⟨hlo,hhi⟩:=(mem_filter.mp hy).2
      refine ⟨⟨y.val-lo,by omega⟩,mem_univ _,?_⟩
      apply Fin.ext
      change lo+(y.val-lo)=y.val
      omega
  rw [card_univ,Fintype.card_fin] at h
  exact h.symm
theorem standardAnchorTag_counts (a b r:ℕ) (hn:3+a+b+r≤n) :
    (univ.filter (fun x:Fin n=>standardAnchorTag a b r x=0)).card=1 ∧
    (univ.filter (fun x:Fin n=>standardAnchorTag a b r x=1)).card=1 ∧
    (univ.filter (fun x:Fin n=>standardAnchorTag a b r x=2)).card=1 ∧
    (univ.filter (fun x:Fin n=>standardAnchorTag a b r x=3)).card=a ∧
    (univ.filter (fun x:Fin n=>standardAnchorTag a b r x=4)).card=b ∧
    (univ.filter (fun x:Fin n=>standardAnchorTag a b r x=5)).card=r ∧
    (univ.filter (fun x:Fin n=>standardAnchorTag a b r x=6)).card=n-(3+a+b+r) := by
  classical
  have h0:(univ.filter (fun x:Fin n=>standardAnchorTag a b r x=0))=univ.filter (fun x:Fin n=>0≤x.val∧x.val<1):=by
    ext x; rw [mem_filter,mem_filter]; simp only [mem_univ,true_and]; unfold standardAnchorTag
    split_ifs <;> omega
  have h1:(univ.filter (fun x:Fin n=>standardAnchorTag a b r x=1))=univ.filter (fun x:Fin n=>1≤x.val∧x.val<2):=by
    ext x; rw [mem_filter,mem_filter]; simp only [mem_univ,true_and]; unfold standardAnchorTag
    split_ifs <;> omega
  have h2:(univ.filter (fun x:Fin n=>standardAnchorTag a b r x=2))=univ.filter (fun x:Fin n=>2≤x.val∧x.val<3):=by
    ext x; rw [mem_filter,mem_filter]; simp only [mem_univ,true_and]; unfold standardAnchorTag
    split_ifs <;> omega
  have h3:(univ.filter (fun x:Fin n=>standardAnchorTag a b r x=3))=univ.filter (fun x:Fin n=>3≤x.val∧x.val<3+a):=by
    ext x; rw [mem_filter,mem_filter]; simp only [mem_univ,true_and]; unfold standardAnchorTag
    split_ifs <;> omega
  have h4:(univ.filter (fun x:Fin n=>standardAnchorTag a b r x=4))=univ.filter (fun x:Fin n=>3+a≤x.val∧x.val<3+a+b):=by
    ext x; rw [mem_filter,mem_filter]; simp only [mem_univ,true_and]; unfold standardAnchorTag
    split_ifs <;> omega
  have h5:(univ.filter (fun x:Fin n=>standardAnchorTag a b r x=5))=univ.filter (fun x:Fin n=>3+a+b≤x.val∧x.val<3+a+b+r):=by
    ext x; rw [mem_filter,mem_filter]; simp only [mem_univ,true_and]; unfold standardAnchorTag
    split_ifs <;> omega
  have h6:(univ.filter (fun x:Fin n=>standardAnchorTag a b r x=6))=univ.filter (fun x:Fin n=>3+a+b+r≤x.val∧x.val<n):=by
    ext x; rw [mem_filter,mem_filter]; simp only [mem_univ,true_and]; unfold standardAnchorTag
    have hx:=x.isLt
    split_ifs <;> omega
  rw [h0,h1,h2,h3,h4,h5,h6,fin_interval_count 0 1 (by omega),fin_interval_count 1 2 (by omega),fin_interval_count 2 3 (by omega),
    fin_interval_count 3 (3+a) (by omega),fin_interval_count (3+a) (3+a+b) (by omega),fin_interval_count (3+a+b) (3+a+b+r) hn,
    fin_interval_count (3+a+b+r) n (by omega)]
  omega
#print axioms standardAnchorTag_counts
end ShapeReduction
