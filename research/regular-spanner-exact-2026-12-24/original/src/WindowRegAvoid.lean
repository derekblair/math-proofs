import GlobalUnifiedLower
open Finset Classical
namespace ShapeReduction
theorem regular_relation_avoid_mid (m d:ℕ) (hd:d+1<m) (hmOdd:m%2=1) (hdEven:d%2=0):
 ∃ R:Fin m→Fin m→Prop, (∀ x y,R x y↔R y x) ∧ (∀ x,¬R x x) ∧
 (∀ x,(univ.filter (R x)).card=d) ∧
 (∀ x y,R x y→ (y-x).val≠m/2 ∧ (y-x).val≠m/2+1) := by
  classical
  have hpar:(m*d)%2=0:=by simp [Nat.mul_mod,hdEven]
  have hm:0<m:=by omega
  let inst : NeZero m:=⟨by omega⟩
  let t:=d/2
  let f:Fin t↪Fin m:=⟨fun i=>⟨i.val+1,by have :=i.isLt; dsimp [t] at *; omega⟩,by intro a b h; apply Fin.ext; have hh:=congrArg Fin.val h; change a.val+1=b.val+1 at hh; omega⟩
  let P:Finset (Fin m):=univ.map f
  let negE:Fin m↪Fin m:=⟨fun x=>-x,fun a b h=>neg_injective h⟩
  let N:=P.map negE
  let c:Fin m:=⟨m/2,by omega⟩
  have hP (x:Fin m):x∈P↔1≤x.val∧x.val≤t:=by
    constructor
    · intro h
      obtain ⟨y,_,hy⟩:=mem_map.mp h
      have hh:y.val+1=x.val:=congrArg Fin.val hy
      have ht:=y.isLt
      omega
    · intro h
      let y:Fin t:=⟨x.val-1,by omega⟩
      exact mem_map.mpr ⟨y,mem_univ _,Fin.ext (by change x.val-1+1=x.val; omega)⟩
  have hN (x:Fin m):x∈N↔-x∈P:=by
    constructor
    · intro h
      obtain ⟨y,hy,he⟩:=mem_map.mp h
      have hh:-y=x:=he
      simpa [←hh] using hy
    · intro h
      exact mem_map.mpr ⟨-x,h,by change -(-x)=x; simp⟩
  have hval (x:Fin m) (hx:x≠0):(-x).val=m-x.val:=by
    rw [Fin.val_neg,ite_eq_right hx]
  have hPN:Disjoint P N:=by
    rw [disjoint_left]
    intro x hx hy
    have hx':= (hP x).mp hx
    have hy':= (hP (-x)).mp ((hN x).mp hy)
    have hne:x≠0:=fun h=>by simp [h] at hx'
    rw [hval x hne] at hy'
    dsimp [t] at *
    omega
  have hPc:P.card=t:=by simp [P,Fintype.card_fin]
  have hNc:N.card=t:=by simp [N,hPc]
  have h0: (0:Fin m)∉P∪N:=by
    simp [mem_union,hP,hN]
  have hnegs (x:Fin m):(-x∈P∪N)↔x∈P∪N:=by simp [mem_union,hN,or_comm]
  let S:=if d%2=0 then P∪N else insert c (P∪N)
  have hodd:d%2≠0→m%2=0:=by
    intro h
    rw [Nat.mul_mod] at hpar
    have hd1:d%2=1:=by omega
    rw [hd1,mul_one,Nat.mod_mod] at hpar
    exact hpar
  have hc0 (h:d%2≠0):c≠0:=by
    intro hh
    have he:m/2=0:=by simpa [c] using congrArg Fin.val hh
    have :=hodd h
    omega
  have hcNeg (h:d%2≠0):-c=c:=by
    apply Fin.ext
    rw [hval c (hc0 h)]
    change m-m/2=m/2
    have :=hodd h
    omega
  have hcFree (h:d%2≠0):c∉P∪N:=by
    intro hh
    rcases mem_union.mp hh with hp|hn
    · have h1:=(hP c).mp hp
      change 1≤m/2∧m/2≤d/2 at h1
      have :=hodd h
      omega
    · have hp: -c∈P:=(hN c).mp hn
      rw [hcNeg h] at hp
      have h1:=(hP c).mp hp
      change 1≤m/2∧m/2≤d/2 at h1
      have :=hodd h
      omega
  have hSc:S.card=d:=by
    by_cases h:d%2=0
    · simp [S,h,card_union_of_disjoint hPN,hPc,hNc]
      dsimp [t]; omega
    · simp [S,h,card_insert_of_notMem (hcFree h),card_union_of_disjoint hPN,hPc,hNc]
      dsimp [t]; omega
  have hS0:(0:Fin m)∉S:=by
    by_cases h:d%2=0
    · simp [S,h,h0]
    · simp [S,h,h0,Ne.symm (hc0 h)]
  have hSsym (x:Fin m):(-x∈S↔x∈S):=by
    by_cases h:d%2=0
    · simp [S,h,hnegs]
    · have he:-x=c↔x=c:=by
        constructor
        · intro h'; have hh:=congrArg Neg.neg h'; simpa [hcNeg h] using hh
        · intro h'; rw [h',hcNeg h]
      simp [S,h,he,hnegs]
  let R:Fin m→Fin m→Prop:=fun x y=>y-x∈S
  refine ⟨R,?_,?_,?_,?_⟩
  · intro x y
    change y-x∈S↔x-y∈S
    rw [←hSsym (x-y)]
    have h:-(x-y)=y-x:=by abel
    rw [h]
  · intro x
    simpa [R] using hS0
  · intro x
    have hh:(univ.filter (R x)).card=S.card:=by
      apply card_bij (fun y _=>y-x)
      · intro y hy
        exact (mem_filter.mp hy).2
      · intro a _ b _ h
        exact sub_left_injective h
      · intro y hy
        refine ⟨y+x,mem_filter.mpr ⟨mem_univ _,?_⟩,by simp⟩
        simpa [R] using hy
    have hEq:(@Finset.filter (Fin m) (R x) (fun a=>Classical.propDecidable (R x a)) univ)=(@Finset.filter (Fin m) (R x) (fun a=>decidableMem (a-x) S) univ):=by ext a; simp
    rw [hEq]
    exact hh.trans hSc
  · intro x y h
    have hxy:y-x∈S:=h
    have hmem:y-x∈P∪N:=by simpa [S,hdEven] using hxy
    rcases mem_union.mp hmem with hP'|hN'
    · have hh:=(hP _).mp hP'
      dsimp [t] at hh
      omega
    · have hh:=(hP _).mp ((hN _).mp hN')
      have hx:(y-x:Fin m)≠0:=by
        intro he
        rw [he,neg_zero] at hh
        simp at hh
      rw [hval _ hx] at hh
      dsimp [t] at hh
      have hlt: (y-x:Fin m).val<m:=(y-x).isLt
      omega
#print axioms regular_relation_avoid_mid
end ShapeReduction
