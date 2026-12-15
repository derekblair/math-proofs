import MathProofs.TomarPencil.AlignedMatching

/-! Any external row has exactly five target partners in a subarray.
Three of the nine rows meet it in a marked symbol and one other row
meets it in the distinguished column. -/
namespace TomarPencil.TD.Skeleton
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {V Y : Finset P} {x : P} {l : L}

omit [DecidableEq L] in
theorem marked_freq (A : T.Subarray S.extra Y) (v : V ∈ S.cols) (i : x ∈ V ∩ Y) :
    T.freq A.rows x = 3 := by
  obtain ⟨W,h⟩ := card_pos.mp (show 0 < (S.cols.erase V).card by
    rw [card_erase_of_mem v,S.cols_card]; decide)
  obtain ⟨n,w⟩ := mem_erase.mp h
  obtain ⟨a,b⟩ := mem_erase.mp v
  obtain ⟨c,d⟩ := mem_erase.mp w
  have count := freq_sum (R := T.fiber A.rows x)
    (Subset.trans (filter_subset _ _) A.sub) d (inter_subset_left (s₂ := Y))
    (fun m j => subset_inter inter_subset_right (A.restrict m (mem_filter.mp j).1 _ d c))
  have one (y) (j : y ∈ W ∩ Y) : T.freq (T.fiber A.rows x) y = 1 := by
    rw [freq,card_eq_one_iff_existsUnique]
    simpa only [fiber,mem_filter,and_assoc] using A.pairs V b a W d c n.symm x i y j
  rw [sum_congr rfl one,sum_const,A.three _ d c] at count
  exact count.symm

def partnersIn (S : T.Skeleton) (l : L) (B : Finset L) :=
  B.filter fun m => (l,m) ∈ S.targets

omit [DecidableEq L] in
theorem agreements_in (A : T.Subarray S.extra Y) (r : l ∈ T.rows) :
    (∑ m ∈ A.rows, (T.agreements l m).card) = 1 + 3 * S.weight Y l := by
  let f (C : Finset P) := ∑ m ∈ A.rows, if (T.symbols m ∩ (T.symbols l ∩ C)).Nonempty
    then 1 else 0
  have value {C : Finset P} {z} (v : C ∈ T.columns) (i : z ∈ C) (j : z ∈ T.symbols l) :
      f C = T.freq A.rows z := by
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
  have base (V) (v : V ∈ S.cols) : f V = 3 * S.marksIn V Y l := by
    obtain ⟨n,b⟩ := mem_erase.mp v
    obtain ⟨x,i,k⟩ := symbol_in r b
    rw [value b i k,mark_symbol r v i k]
    split
    · rename_i h
      exact marked_freq A v (mem_inter.mpr ⟨i,h⟩)
    rename_i h
    rw [mul_zero,freq,card_eq_zero]
    exact eq_empty_of_forall_notMem fun m j => h
      (A.restrict _ (mem_filter.mp j).1 _ b n (mem_inter.mpr ⟨(mem_filter.mp j).2,i⟩))
  have fifth : f S.extra = 1 := by
    obtain ⟨x,i,k⟩ := symbol_in r S.column
    rw [value S.column i k,freq,card_eq_one_iff_existsUnique]
    simpa only [fiber,mem_filter] using A.fifth x i
  simp only [agreements,card_filter]
  rw [sum_comm]
  change (∑ C ∈ T.columns, f C) = _
  have all : T.columns = insert S.extra S.cols := (insert_erase S.column).symm
  rw [all,sum_insert (show S.extra ∉ S.cols from notMem_erase _ _),fifth,
    sum_congr rfl base,← mul_sum,S.weight_columns]

theorem internal_agreement (A : T.Subarray S.extra Y) {m : L}
    (r : l ∈ A.rows) (s : m ∈ A.rows) (ne : l ≠ m) :
    ∃! V, V ∈ S.cols ∧ V ∈ T.agreements l m := by
  have cnt := agreements_in A (A.sub r)
  rw [S.full_row A r,← add_sum_erase _ _ r,agreements_self (A.sub r)] at cnt
  have size : (T.agreements l m).card = 1 := by
    have w := agreements_le (A.sub r) (A.sub s) ne
    by_contra bad
    have small := sum_lt_sum (s := A.rows.erase l)
      (f := fun n => (T.agreements l n).card) (g := fun _ => 1)
      (fun _ i => agreements_le (A.sub r) (A.sub (mem_erase.mp i).2) (mem_erase.mp i).1.symm)
      ⟨m,mem_erase.mpr ⟨ne.symm,s⟩,by omega⟩
    rw [sum_const,card_erase_of_mem r,A.nine,smul_eq_mul] at small
    omega
  obtain ⟨V,i⟩ := card_pos.mp (show 0 < (T.agreements l m).card by omega)
  obtain ⟨v,y,j,k,b⟩ := agrees i
  have d : V ≠ S.extra := by
    rintro rfl
    exact ne ((A.fifth y j).unique ⟨r,k⟩ ⟨s,b⟩)
  exact ⟨V,⟨mem_erase.mpr ⟨d,v⟩,i⟩,fun _ t => card_le_one.mp size.le _ t.2 _ i⟩

theorem five_partners (A : T.Subarray S.extra Y) (r : l ∈ T.rows) (out : l ∉ A.rows) :
    (S.partnersIn l A.rows).card = 5 := by
  have h : (∑ m ∈ A.rows, (T.agreements l m).card) + (S.partnersIn l A.rows).card = 9 := by
    rw [partnersIn,card_filter,← sum_add_distrib]
    have unit (m) (i : m ∈ A.rows) :
        (T.agreements l m).card + (if (l,m) ∈ S.targets then 1 else 0) = 1 := by
      simp only [S.target_iff r (A.sub i)]
      have := agreements_le r (A.sub i) (fun e => out (e.symm ▸ i))
      split <;> omega
    rw [sum_congr rfl unit,sum_const,A.nine,smul_eq_mul]
  rw [agreements_in A r] at h
  have z := S.partial_row A r out
  have e := S.row_mod A r
  omega

end TomarPencil.TD.Skeleton
