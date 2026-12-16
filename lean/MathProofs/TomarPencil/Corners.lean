import MathProofs.TomarPencil.SideClasses

/-! In a mixed square each common double has a unique row carrying
a fifth double. The other two rows of its class form a target. -/
namespace TomarPencil.TD.Skeleton.Selection
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U V W X Y Z : Finset P} {D : Finset (Finset P)} {o x y : P}
  (Q : S.Selection U D o) {l m : L}

variable {n : L} {e c : P}

theorem far_of_column (a : l ∈ Q.rows) (b : m ∈ Q.rows) (n : l ≠ m)
    (k : V ∈ T.agreements l m) (z : V = U ∨ V = S.extra) : Q.Far l m := by
  intro W w h
  have eq := card_le_one.mp (agreements_le (Q.subset_rows a) (Q.subset_rows b) n) _ h _ k
  obtain ⟨i,j⟩ := Q.side_col w
  rcases z with rfl|rfl
  · exact j eq
  exact (mem_erase.mp i).1 eq

theorem no_agreement (a : l ∈ Q.rows) (b : m ∈ Q.rows) (p : (l,m) ∈ S.targets)
    (v : V ∈ T.agreements l m) : False := by
  have z := (S.target_iff (Q.subset_rows a) (Q.subset_rows b)).mp p
  exact notMem_empty _ (card_eq_zero.mp z ▸ v : V ∈ (∅ : Finset (Finset P)))

theorem far_cases (a : l ∈ Q.rows) (b : m ∈ Q.rows) (f : Q.Far l m) :
    U ∈ T.agreements l m ∨ S.extra ∈ T.agreements l m ∨ (l,m) ∈ S.targets := by
  by_cases k : (l,m) ∈ S.targets
  · exact .inr (.inr k)
  obtain ⟨V,v⟩ := card_pos.mp (Nat.pos_of_ne_zero
    (mt (S.target_iff (Q.subset_rows a) (Q.subset_rows b)).mpr k))
  by_cases j : V = S.extra
  · exact .inr (.inl (j ▸ v))
  have t : V ∈ S.cols := mem_erase.mpr ⟨j,(agrees v).1⟩
  rw [Q.quad.covers] at t
  rcases mem_insert.mp t with eq|w
  · exact .inl (eq ▸ v)
  exact (f _ w v).elim

theorem across {V : Finset P} (a : l ∈ Q.rows) (i : x ∈ V)
    (k : x ∈ T.symbols l) (t : V ∈ T.agreements l m) : x ∈ T.symbols m := by
  obtain ⟨v,y,j,p,q⟩ := agrees t
  exact (same_symbol (Q.subset_rows a) v j i p k) ▸ q

theorem far_of_target (a : l ∈ Q.rows) (b : m ∈ Q.rows) (p : (l,m) ∈ S.targets) :
    Q.Far l m := fun _ _ h => Q.no_agreement a b p h

theorem swap_target (a : l ∈ Q.rows) (b : m ∈ Q.rows) (p : (l,m) ∈ S.targets) :
    (m,l) ∈ S.targets := by
  rw [S.target_iff (Q.subset_rows b) (Q.subset_rows a),card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro V v
  obtain ⟨i,x,s,t,u⟩ := agrees v
  exact Q.no_agreement a b p (agree_col i s u t)

theorem second_row (a : l ∈ Q.rows) (i : x ∈ T.symbols l) (d : T.freq Q.rows x = 2) :
    ∃ m ∈ Q.rows, x ∈ T.symbols m ∧ m ≠ l := by
  have k : l ∈ T.fiber Q.rows x := mem_filter.mpr ⟨a,i⟩
  obtain ⟨m,h⟩ := card_pos.mp (show 0 < ((T.fiber Q.rows x).erase l).card by
    unfold freq at d
    rw [card_erase_of_mem k,d]; decide)
  obtain ⟨n,r⟩ := mem_erase.mp h
  exact ⟨m,(mem_filter.mp r).1,(mem_filter.mp r).2,n⟩

theorem single_pair (a : l ∈ Q.rows) (b : m ∈ Q.rows) (k : x ∈ T.symbols l)
    (j : x ∈ T.symbols m) (one : T.freq Q.rows x = 1) : l = m :=
  card_le_one.mp (show (T.fiber Q.rows x).card ≤ 1 from one.le)
    _ (mem_filter.mpr ⟨a,k⟩) _ (mem_filter.mpr ⟨b,j⟩)

/-- One corner of the array, with H at the common double x and fifth
double e. The two arms have a fifth singleton and a common singleton. -/
structure Corner (x e : P) where
  H : L
  Lft : L
  Rgt : L
  y : P
  c : P
  h : H ∈ Q.rows
  lt : Lft ∈ Q.rows
  rt : Rgt ∈ Q.rows
  common : x ∈ U
  extra : e ∈ S.extra
  other : y ∈ U
  simple : c ∈ S.extra
  hx : x ∈ T.symbols H
  he : e ∈ T.symbols H
  lx : x ∈ T.symbols Lft
  lc : c ∈ T.symbols Lft
  ry : y ∈ T.symbols Rgt
  re : e ∈ T.symbols Rgt
  dx : T.freq Q.rows x = 2
  de : T.freq Q.rows e = 2
  sy : T.freq Q.rows y = 1
  sc : T.freq Q.rows c = 1
  edge : (Lft,Rgt) ∈ S.targets

theorem corner_of_hub (a : l ∈ Q.rows) (i : x ∈ U) (j : e ∈ S.extra)
    (k : x ∈ T.symbols l) (z : e ∈ T.symbols l)
    (dx : T.freq Q.rows x = 2) (de : T.freq Q.rows e = 2) :
    ∃ K : Q.Corner x e, K.H = l := by
  obtain ⟨m,b,p,s⟩ := Q.second_row a k dx
  obtain ⟨n,d,q,t⟩ := Q.second_row a z de
  obtain ⟨w,u⟩ := mem_erase.mp Q.quad.u
  have pair := T.orthogonal _ u _ S.column w _ i _ j
  have mn : m ≠ n := by
    intro eq
    subst n
    exact s (pair.unique ⟨Q.subset_rows b,p,q⟩ ⟨Q.subset_rows a,k,z⟩)
  have f := Q.far_of_column a b s.symm (agree_col u i k p) (.inl rfl)
  have g := Q.far_of_column a d t.symm (agree_col S.column j z q) (.inr rfl)
  have target : (m,n) ∈ S.targets := by
    rcases Q.far_cases b d (Q.far_trans a b d f g mn) with h|h|h
    · exact (t (pair.unique ⟨Q.subset_rows d,Q.across b i p h,q⟩ ⟨Q.subset_rows a,k,z⟩)).elim
    · obtain ⟨v,y,r,xm,xn⟩ := agrees h
      have eq := same_symbol (Q.subset_rows d) v r j xn q
      exact (s (pair.unique ⟨Q.subset_rows b,p,eq ▸ xm⟩ ⟨Q.subset_rows a,k,z⟩)).elim
    exact h
  obtain ⟨c,cc,cg⟩ := symbol_in (Q.subset_rows b) S.column
  obtain ⟨y,yy,yg⟩ := symbol_in (Q.subset_rows d) u
  have left := Q.overlap b i p cc cg
  have right := Q.overlap d yy yg j q
  have lpos : 0 < (Q.partners m).card :=
    card_pos.mpr ⟨n,mem_filter.mpr ⟨d,target⟩⟩
  have rpos : 0 < (Q.partners n).card :=
    card_pos.mpr ⟨m,mem_filter.mpr ⟨b,Q.swap_target b d target⟩⟩
  have cp : 0 < T.freq Q.rows c := card_pos.mpr ⟨m,mem_filter.mpr ⟨b,cg⟩⟩
  have yp : 0 < T.freq Q.rows y := card_pos.mpr ⟨n,mem_filter.mpr ⟨d,yg⟩⟩
  exact ⟨⟨l,m,n,y,c,a,b,d,i,j,yy,cc,k,z,p,cg,yg,q,dx,de,by omega,by omega,target⟩,rfl⟩

theorem corner_at (h : Q.Matching) (i : x ∈ U) (dx : T.freq Q.rows x = 2) :
    ∃ e, Nonempty (Q.Corner x e) := by
  obtain ⟨l,k⟩ := card_pos.mp (show 0 < (T.fiber Q.rows x).card from
    Nat.lt_of_lt_of_eq (by decide : 0 < 2) dx.symm)
  obtain ⟨a,p⟩ := mem_filter.mp k
  obtain ⟨c,j,q⟩ := symbol_in (Q.subset_rows a) S.column
  have cp : 0 < T.freq Q.rows c := card_pos.mpr ⟨l,mem_filter.mpr ⟨a,q⟩⟩
  have top := Q.extra_freq j
  by_cases two : T.freq Q.rows c = 2
  · obtain ⟨C,_⟩ := Q.corner_of_hub a i j p q dx two
    exact ⟨c,⟨C⟩⟩
  have dp := Q.overlap a i p j q
  obtain ⟨n,g⟩ := card_pos.mp (show 0 < (Q.partners l).card by omega)
  obtain ⟨d,t⟩ := mem_filter.mp g
  obtain ⟨m,b,r,ne⟩ := Q.second_row a p dx
  have u := (mem_erase.mp Q.quad.u).2
  have f := Q.far_of_column a b ne.symm (agree_col u i p r) (.inl rfl)
  have nx : x ∉ T.symbols n := fun w => Q.no_agreement a d t (agree_col u i p w)
  have mn : m ≠ n := fun e => nx (e ▸ r)
  rcases Q.far_cases b d (Q.far_trans a b d f (Q.far_of_target a d t) mn) with e|e|e
  · exact (nx (Q.across b i r e)).elim
  · obtain ⟨_,y,yc,ym,yn⟩ := agrees e
    have yt := Q.extra_freq yc
    have le : 1 < T.freq Q.rows y := one_lt_card.mpr
      ⟨m,mem_filter.mpr ⟨b,ym⟩,n,mem_filter.mpr ⟨d,yn⟩,mn⟩
    obtain ⟨C,_⟩ := Q.corner_of_hub b i yc r ym dx (by omega)
    exact ⟨y,⟨C⟩⟩
  exact (ne (h _ _ _ (Q.mem_rows.mp d) (Q.mem_rows.mp b) (Q.mem_rows.mp a)
    (Q.swap_target b d e) (Q.swap_target a d t))).elim

namespace Corner
variable {Q : S.Selection U D o} (A : Q.Corner x e)

theorem left_ne : A.Lft ≠ A.H := by
  intro eq
  have same := same_symbol (Q.subset_rows A.h) S.column A.simple A.extra
    (eq ▸ A.lc) A.he
  have one := A.sc
  rw [same,A.de] at one
  contradiction

theorem right_ne : A.Rgt ≠ A.H := by
  intro eq
  have same := same_symbol (Q.subset_rows A.h) (mem_erase.mp Q.quad.u).2 A.other A.common
    (eq ▸ A.ry) A.hx
  have one := A.sy
  rw [same,A.dx] at one
  contradiction

theorem hub_of_common {f} (B : Q.Corner x f) : A.H = B.H := by
  by_contra n
  have eq : A.Lft ≠ B.H := by
    intro k
    have s := same_symbol (Q.subset_rows B.h) S.column A.simple B.extra (k ▸ A.lc) B.he
    have c := A.sc
    rw [s,B.de] at c
    contradiction
  have sub : ({A.Lft,A.H,B.H} : Finset L) ⊆ T.fiber Q.rows x :=
    insert_subset (mem_filter.mpr ⟨A.lt,A.lx⟩) (insert_subset (mem_filter.mpr ⟨A.h,A.hx⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨B.h,B.hx⟩)))
  have t := card_le_card sub
  have d := A.dx
  unfold freq at d
  simp [A.left_ne,n,eq,d] at t

theorem hub_of_extra {u} (B : Q.Corner u e) : A.H = B.H := by
  by_contra n
  have eq : A.Rgt ≠ B.H := by
    intro k
    have s := same_symbol (Q.subset_rows B.h) (mem_erase.mp Q.quad.u).2
      A.other B.common (k ▸ A.ry) B.hx
    have c := A.sy
    rw [s,B.dx] at c
    contradiction
  have sub : ({A.Rgt,A.H,B.H} : Finset L) ⊆ T.fiber Q.rows e :=
    insert_subset (mem_filter.mpr ⟨A.rt,A.re⟩) (insert_subset (mem_filter.mpr ⟨A.h,A.he⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨B.h,B.he⟩)))
  have t := card_le_card sub
  have d := A.de
  unfold freq at d
  simp [A.right_ne,n,eq,d] at t

theorem far_left : Q.Far A.H A.Lft :=
  Q.far_of_column A.h A.lt A.left_ne.symm
    (agree_col (mem_erase.mp Q.quad.u).2 A.common A.hx A.lx) (.inl rfl)

theorem far_right : Q.Far A.H A.Rgt :=
  Q.far_of_column A.h A.rt A.right_ne.symm
    (agree_col S.column A.extra A.he A.re) (.inr rfl)

end Corner
end TomarPencil.TD.Skeleton.Selection
