import MathProofs.TomarPencil.SlotDegrees

/-! Two transversal rows are a target precisely when they agree in no
column. Counting all agreements in a square determines the internal
target degree at each row. -/
namespace TomarPencil.TD
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U V W X Y Z : Finset P} {D : Finset (Finset P)} {o x y : P}
  {l m : L} {R : Finset L}

def agreements (T : TD P L) (l m : L) :=
  T.columns.filter fun V => (T.symbols m ∩ (T.symbols l ∩ V)).Nonempty

omit [DecidableEq L] in
theorem agrees (a : V ∈ T.agreements l m) :
    V ∈ T.columns ∧ ∃ x ∈ V, x ∈ T.symbols l ∧ x ∈ T.symbols m := by
  obtain ⟨v,x,b⟩ := mem_filter.mp a
  obtain ⟨c,d⟩ := mem_inter.mp b
  exact ⟨v,x,(mem_inter.mp d).2,(mem_inter.mp d).1,c⟩

omit [DecidableEq L] in
theorem agree_col (v : V ∈ T.columns) (a : x ∈ V) (b : x ∈ T.symbols l)
    (c : x ∈ T.symbols m) : V ∈ T.agreements l m :=
  mem_filter.mpr ⟨v,x,mem_inter.mpr ⟨c,mem_inter.mpr ⟨b,a⟩⟩⟩

omit [DecidableEq L] in
theorem agreements_self (r : l ∈ T.rows) : (T.agreements l l).card = 5 := by
  suffices T.agreements l l = T.columns by rw [this,T.five]
  refine Subset.antisymm (filter_subset _ _) fun V v => ?_
  obtain ⟨x,i,b⟩ := symbol_in r v
  exact agree_col v i b b

omit [DecidableEq L] in
theorem agreements_le (r : l ∈ T.rows) (s : m ∈ T.rows) (n : l ≠ m) :
    (T.agreements l m).card ≤ 1 := by
  apply card_le_one.mpr
  intro V a W b
  obtain ⟨v,x,i,c,d⟩ := agrees a
  obtain ⟨w,y,j,e,f⟩ := agrees b
  by_contra ne
  exact n ((T.orthogonal _ v _ w ne _ i _ j).unique ⟨r,c,e⟩ ⟨s,d,f⟩)

namespace Skeleton

omit [DecidableEq L] in
theorem off_axis (S : T.Skeleton) (r : l ∈ T.rows) : Disjoint (S.block l) (S.block S.axis) := by
  rw [S.trans] at r
  exact (mem_filter.mp r).2

omit [DecidableEq L] in
theorem row_ne_axis (S : T.Skeleton) (r : l ∈ T.rows) : l ≠ S.axis := by
  intro e
  have d := S.off_axis r
  rw [e,disjoint_self] at d
  have c := (S.four _ S.axis_in).1
  rw [d] at c
  contradiction

theorem target_iff (S : T.Skeleton) (r : l ∈ T.rows) (s : m ∈ T.rows) :
    (l,m) ∈ S.targets ↔ (T.agreements l m).card = 0 := by
  rw [card_eq_zero]
  constructor
  · intro h
    obtain ⟨p,q⟩ := mem_sdiff.mp h
    have d := (mem_filter.mp p).2
    apply eq_empty_of_forall_notMem
    intro V a
    obtain ⟨v,x,i,c,e⟩ := agrees a
    by_cases n : V = S.extra
    · have ne : l ≠ m := by
        intro he
        subst m
        have k := (S.four _ (S.row_line r)).1
        rw [disjoint_self.mp d] at k
        contradiction
      exact q (mem_biUnion.mpr ⟨x,n ▸ i,pair_iff.mpr
        ⟨mem_insert_of_mem (mem_filter.mpr ⟨r,c⟩),mem_insert_of_mem (mem_filter.mpr ⟨s,e⟩),ne⟩⟩)
    have j := (mem_sdiff.mp (S.subset (mem_erase.mpr ⟨n,v⟩) i)).1
    change Disjoint (S.block l) (S.block m) at d
    rw [S.trace _ r,S.trace _ s] at d
    exact disjoint_left.mp d (mem_inter.mpr ⟨c,j⟩) (mem_inter.mpr ⟨e,j⟩)
  intro eq
  have no (V) (v : V ∈ T.columns) (x) (i : x ∈ V) (a : x ∈ T.symbols l) (b : x ∈ T.symbols m) :
      False := by
    have k := agree_col v i a b
    rw [eq] at k
    exact notMem_empty _ k
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨S.row_line r,S.row_line s⟩,?_⟩,?_⟩
  · refine disjoint_left.mpr fun x a b => ?_
    have na := disjoint_left.mp (S.off_axis r) a
    change x ∈ S.block l at a
    change x ∈ S.block m at b
    rw [S.trace _ r] at a
    rw [S.trace _ s] at b
    obtain ⟨V,v,_,i⟩ := S.column_of (mem_sdiff.mpr ⟨(mem_inter.mp a).2,na⟩)
    exact no V v x i (mem_inter.mp a).1 (mem_inter.mp b).1
  intro h
  obtain ⟨x,i,a⟩ := mem_biUnion.mp h
  obtain ⟨b,c,_⟩ := pair_iff.mp a
  exact no _ S.column _ i (mem_filter.mp ((mem_insert.mp b).resolve_left (S.row_ne_axis r))).2
    (mem_filter.mp ((mem_insert.mp c).resolve_left (S.row_ne_axis s))).2

namespace Selection
variable (Q : S.Selection U D o)

def partners (l : L) := Q.rows.filter fun m => (l,m) ∈ S.targets

theorem count_partners (k : l ∈ Q.rows) :
    (∑ m ∈ Q.rows, (T.agreements l m).card) + (Q.partners l).card = 13 := by
  have r := Q.subset_rows k
  rw [partners,card_filter,← sum_add_distrib]
  have h (m) (j : m ∈ Q.rows) :
      (T.agreements l m).card + (if (l,m) ∈ S.targets then 1 else 0) =
        1 + (if m = l then 4 else 0) := by
    have s := Q.subset_rows j
    simp only [S.target_iff r s]
    by_cases n : m = l
    · subst m
      rw [agreements_self r]
      simp
    have a := agreements_le r s (Ne.symm n)
    rw [ite_eq_right n]
    split <;> omega
  rw [sum_congr rfl h,sum_add_distrib]
  simp [Q.nine,k]

theorem overlap (k : l ∈ Q.rows) (a : x ∈ U) (b : x ∈ T.symbols l)
    (c : y ∈ S.extra) (d : y ∈ T.symbols l) :
    T.freq Q.rows x + T.freq Q.rows y + (Q.partners l).card = 4 := by
  let f (C : Finset P) := ∑ m ∈ Q.rows, if (T.symbols m ∩ (T.symbols l ∩ C)).Nonempty
    then 1 else 0
  have r := Q.subset_rows k
  have value {C : Finset P} {z} (v : C ∈ T.columns) (i : z ∈ C) (j : z ∈ T.symbols l) :
      f C = T.freq Q.rows z := by
    have eq : T.symbols l ∩ C = {z} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨j,i⟩))
        (by rw [T.one _ r _ v,card_singleton])).symm
    have test (m) : (T.symbols m ∩ {z}).Nonempty ↔ z ∈ T.symbols m := by
      constructor
      · rintro ⟨x,h⟩
        obtain ⟨t,j⟩ := mem_inter.mp h
        exact mem_singleton.mp j ▸ t
      exact fun t => ⟨z,mem_inter.mpr ⟨t,mem_singleton_self _⟩⟩
    simp only [f,eq,test,freq,fiber,card_filter]
  have h := Q.count_partners k
  simp only [agreements,card_filter] at h
  rw [sum_comm] at h
  change (∑ C ∈ T.columns, f C) + _ = _ at h
  have all : T.columns = insert S.extra S.cols := (insert_erase S.column).symm
  obtain ⟨_,_,g,i,j⟩ := Q.mem_rows.mp k
  obtain ⟨p,u,e⟩ := (touches r Q.quad.v).mpr g
  obtain ⟨q,v,t⟩ := (touches r Q.quad.w).mpr i
  obtain ⟨s,w,z⟩ := (touches r Q.quad.x).mpr j
  rw [all,sum_insert (show S.extra ∉ S.cols from notMem_erase _ _),Q.quad.covers,
    sum_insert (by simp [Q.quad.uv,Q.quad.uw,Q.quad.ux]),
    sum_insert (by simp [Q.quad.vw,Q.quad.vx]),sum_insert (by simp [Q.quad.wx]),sum_singleton,
    value S.column c d,value (mem_erase.mp Q.quad.u).2 a b,
    value (mem_erase.mp Q.quad.v).2 (mem_inter.mp u).1 e,Q.v_freq u,
    value (mem_erase.mp Q.quad.w).2 (mem_inter.mp v).1 t,Q.w_freq v,
    value (mem_erase.mp Q.quad.x).2 (mem_inter.mp w).1 z,Q.x_freq w] at h
  omega

theorem lower (h : Q.Matching) (k : l ∈ Q.rows) (a : x ∈ U) (b : x ∈ T.symbols l)
    (c : y ∈ S.extra) (d : y ∈ T.symbols l) : 3 ≤ T.freq Q.rows x + T.freq Q.rows y := by
  have j : (Q.partners l).card ≤ 1 := by
    refine card_le_one.mpr fun m i n j => ?_
    obtain ⟨s,t⟩ := mem_filter.mp i
    obtain ⟨u,v⟩ := mem_filter.mp j
    exact h _ _ _ (Q.mem_rows.mp k) (Q.mem_rows.mp s) (Q.mem_rows.mp u) t v
  have e := Q.overlap k a b c d
  omega

end Selection
end Skeleton
end TomarPencil.TD
