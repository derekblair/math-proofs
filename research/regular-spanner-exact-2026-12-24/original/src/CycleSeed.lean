import UnionSeed
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
noncomputable section
variable {n:ℕ} [NeZero n]
def cycRel (x y:Fin n) : Prop := y=x+1 ∨ y=x-1
def cycSquareRel (x y:Fin n) : Prop := cycRel x y ∨ y=x+2 ∨ y=x-2
def cycAdj (x y:Fin n) : Bool := decide (cycRel x y)
theorem fin_natCast_ne_zero {a:ℕ} (ha:0<a) (han:a<n) : Fin.ofNat n a≠0 := by
  intro h
  have he:=congrArg Fin.val h
  simp [Fin.ofNat_eq_cast,Fin.val_natCast,Nat.mod_eq_of_lt han] at he
  omega
theorem cycSymm (x y:Fin n) : cycRel x y↔cycRel y x := by
  unfold cycRel
  constructor
  · rintro (h|h)
    · exact Or.inr (by rw [h]; abel)
    · exact Or.inl (by rw [h]; abel)
  · rintro (h|h)
    · exact Or.inr (by rw [h]; abel)
    · exact Or.inl (by rw [h]; abel)
theorem cycSquareSymm (x y:Fin n) : cycSquareRel x y↔cycSquareRel y x := by
  unfold cycSquareRel
  constructor
  · rintro (h|h|h)
    · exact Or.inl ((cycSymm _ _).mp h)
    · exact Or.inr (Or.inr (by rw [h]; abel))
    · exact Or.inr (Or.inl (by rw [h]; abel))
  · rintro (h|h|h)
    · exact Or.inl ((cycSymm _ _).mpr h)
    · exact Or.inr (Or.inr (by rw [h]; abel))
    · exact Or.inr (Or.inl (by rw [h]; abel))
theorem cycLoop (hn:3≤n) (x:Fin n) : ¬cycRel x x := by
  have h1: (1:Fin n)≠0:=fin_natCast_ne_zero (a:=1) (by decide) (by omega)
  rintro (h|h)
  · apply h1
    calc
      (1:Fin n)=x+1-x:=by abel
      _=0:=by rw [←h]; simp
  · apply h1
    calc
      (1:Fin n)=x-(x-1):=by abel
      _=0:=by rw [←h]; simp
theorem cycSquareLoop (hn:5≤n) (x:Fin n) : ¬cycSquareRel x x := by
  have h2: (2:Fin n)≠0:=fin_natCast_ne_zero (a:=2) (by decide) (by omega)
  rintro (h|h|h)
  · exact cycLoop (by omega) x h
  · apply h2
    calc
      (2:Fin n)=x+2-x:=by abel
      _=0:=by rw [←h]; simp
  · apply h2
    calc
      (2:Fin n)=x-(x-2):=by abel
      _=0:=by rw [←h]; simp
theorem cycAdjSymm (x y:Fin n) : cycAdj x y=cycAdj y x := by
  simp [cycAdj,cycSymm x y]
theorem cycAdjLoop (hn:3≤n) (x:Fin n) : cycAdj x x=false := by
  simp [cycAdj,cycLoop hn x]
theorem cycCover (hn:5≤n) (x y:Fin n) (h:cycSquareRel x y) : stripNear cycAdj univ x y := by
  have h2 : (2:Fin n)=1+1 := by
    apply Fin.ext
    simp [Fin.val_add,Nat.mod_eq_of_lt (show 1<n by omega),Nat.mod_eq_of_lt (show 2<n by omega)]
  rcases h with h|h|h
  · exact Or.inr (Or.inl (by simpa [cycAdj] using h))
  · refine Or.inr (Or.inr ⟨x+1,mem_univ _,?_,?_⟩)
    · simp [cycAdj,cycRel]
    · have he:y=(x+1)+1:=by rw [h,h2]; abel
      simp [cycAdj,cycRel,he]
  · refine Or.inr (Or.inr ⟨x-1,mem_univ _,?_,?_⟩)
    · simp [cycAdj,cycRel]
    · have he:y=(x-1)-1:=by rw [h,h2]; abel
      simp [cycAdj,cycRel,he]
theorem cycDistinct (hn:3≤n) (x:Fin n) : x+1≠x-1 := by
  have h2 : (2:Fin n)=1+1 := by
    apply Fin.ext
    simp [Fin.val_add,Nat.mod_eq_of_lt (show 1<n by omega),Nat.mod_eq_of_lt (show 2<n by omega)]
  have hz : (2:Fin n)≠0:=fin_natCast_ne_zero (a:=2) (by decide) (by omega)
  intro h
  apply hz
  calc
    (2:Fin n)=x+1-(x-1):=by rw [h2]; abel
    _=0:=by rw [h]; simp
theorem cycRelDegree (hn:3≤n) (x:Fin n) : (univ.filter (cycRel x)).card=2 := by
  have h:(univ.filter (cycRel x))={x+1,x-1}:=by ext y; simp [cycRel]
  rw [h,card_pair (cycDistinct hn x)]
theorem cycSquareDegree (hn:5≤n) (x:Fin n) : (univ.filter (cycSquareRel x)).card=4 := by
  have h1 : (1:Fin n)≠0:=fin_natCast_ne_zero (a:=1) (by decide) (by omega)
  have h3 : (3:Fin n)≠0:=fin_natCast_ne_zero (a:=3) (by decide) (by omega)
  have h4 : (4:Fin n)≠0:=fin_natCast_ne_zero (a:=4) (by decide) (by omega)
  have e2 : (2:Fin n)=1+1 := by
    apply Fin.ext
    simp [Fin.val_add,Nat.mod_eq_of_lt (show 1<n by omega),Nat.mod_eq_of_lt (show 2<n by omega)]
  have e3 : (3:Fin n)=1+2 := by
    apply Fin.ext
    simp [Fin.val_add,Nat.mod_eq_of_lt (show 1<n by omega),Nat.mod_eq_of_lt (show 2<n by omega),Nat.mod_eq_of_lt (show 3<n by omega)]
  have e4 : (4:Fin n)=2+2 := by
    apply Fin.ext
    simp [Fin.val_add,Nat.mod_eq_of_lt (show 2<n by omega),Nat.mod_eq_of_lt (show 4<n by omega)]
  have h12:x+1≠x+2:=by
    intro h
    apply h1
    calc
      (1:Fin n)=x+2-(x+1):=by rw [e2]; abel
      _=0:=by rw [h]; simp
  have h13:x+1≠x-2:=by
    intro h
    apply h3
    calc
      (3:Fin n)=x+1-(x-2):=by rw [e3]; abel
      _=0:=by rw [h]; simp
  have h23:x-1≠x+2:=by
    intro h
    apply h3
    calc
      (3:Fin n)=x+2-(x-1):=by rw [e3]; abel
      _=0:=by rw [h]; simp
  have h24:x-1≠x-2:=by
    intro h
    apply h1
    calc
      (1:Fin n)=x-1-(x-2):=by rw [e2]; abel
      _=0:=by rw [h]; simp
  have h34:x+2≠x-2:=by
    intro h
    apply h4
    calc
      (4:Fin n)=x+2-(x-2):=by rw [e4]; abel
      _=0:=by rw [h]; simp
  have h:(univ.filter (cycSquareRel x))={x+1,x-1,x+2,x-2}:=by
    ext y
    simp [cycSquareRel,cycRel,or_assoc]
  rw [h,card_insert_of_notMem (by simp [cycDistinct (by omega) x,h12,h13]),
    card_insert_of_notMem (by simp [h23,h24]),card_pair h34]
theorem cycEdgeCount (hn:3≤n) : (edgeSet (cycAdj : Fin n→Fin n→Bool)).card=n := by
  have hd : ∀ x:Fin n,GraphClassRows.d cycAdj x=2:=by
    intro x
    rw [←nbr_card]
    have h:nbr cycAdj x=univ.filter (cycRel x):=by ext y; simp [nbr,cycAdj]
    rw [h,cycRelDegree hn x]
  have hsum:=degreeSumEdges cycAdj cycAdjSymm (cycAdjLoop hn)
  simp_rw [hd] at hsum
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hsum
  change n*2=2*(edgeSet (cycAdj:Fin n→Fin n→Bool)).card at hsum
  omega
theorem cycle_good2 (hn:3≤n) : GoodSeed 2 n n :=
  ⟨cycAdj,cycRel,cycAdjSymm,cycAdjLoop hn,cycSymm,cycLoop hn,cycRelDegree hn,
    fun x y h=>by simpa [cycAdj] using h,
    fun x y h=>Or.inr (Or.inl (by simpa [cycAdj] using h)),cycEdgeCount hn⟩
theorem cycle_good4 (hn:5≤n) : GoodSeed 4 n n :=
  ⟨cycAdj,cycSquareRel,cycAdjSymm,cycAdjLoop (by omega),cycSquareSymm,cycSquareLoop hn,cycSquareDegree hn,
    fun x y h=>Or.inl (by simpa [cycAdj] using h),cycCover hn,cycEdgeCount (by omega)⟩
omit [NeZero n] in
theorem lowEven_nonzero_exact {k:ℕ} (hk:k=2∨k=4) (hn:k+1≤n) (hr:n%(k+1)≠0) :
    GoodSeed k n (n-n/(k+1)+1) ∧ ∀ e,GoodSeed k n e→n-n/(k+1)+1≤e := by
  let q:=n/(k+1)
  let r:=n%(k+1)
  have hq:1≤q:=(Nat.le_div_iff_mul_le (by omega : 0<k+1)).2 (by simpa using hn)
  have hnr:(k+1)*q+r=n:=Nat.div_add_mod n (k+1)
  have hqle:q≤n:=Nat.div_le_self _ _
  have hm:3≤k+1+r:=by omega
  have : NeZero (k+1+r) := ⟨by omega⟩
  have hseed:GoodSeed k (k+1+r) (k+1+r) := by
    rcases hk with h|h
    · subst k
      exact cycle_good2 hm
    · subst k
      exact cycle_good4 (by omega)
  have hext:=goodSeed_extend (q-1) hseed
  have hmul:q*(k+1)=(q-1)*(k+1)+(k+1):=by
    have h: q=(q-1)+1:=by omega
    conv_lhs => rw [h,add_mul,one_mul]
  have hmul' : (q-1)*(k+1)=(q-1)*k+(q-1):=by rw [mul_add,mul_one]
  have hn':(q-1)*(k+1)+(k+1+r)=n:=by rw [mul_comm (k+1) q] at hnr; omega
  have he':(q-1)*k+(k+1+r)=n-q+1:=by omega
  constructor
  · rw [hn',he'] at hext
    exact hext
  · intro e he
    obtain ⟨A,Q,hs,hl,hqs,hql,hqd,haq,hcov,hee⟩:=he
    have h:=graph_nonzero_residue_lower A Q (by omega : 2≤k) hs hl haq hqs hqd hql hcov hr
    rw [hee] at h
    change n-q+1≤e
    change n+1≤e+q at h
    omega
#print axioms lowEven_nonzero_exact
#print axioms cycle_good2
#print axioms cycle_good4
#print axioms cycSquareDegree
#print axioms cycRelDegree
#print axioms cycCover
end
end ShapeReduction
