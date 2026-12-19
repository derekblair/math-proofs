import MathProofs.TomarPencil.SymbolPattern

/-! A uniform square supplies a full additional subarray. Its marked
common triple is therefore forced onto a line in the given direction. -/
namespace TomarPencil.TD.Skeleton.Selection
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U V W X Y Z : Finset P} {D : Finset (Finset P)} {o x y : P}
  (Q : S.Selection U D o) {l m : L}

def marks := (S.cols.biUnion id).filter fun z => T.freq Q.rows z = 3

theorem marked (v : V ∈ S.cols) (i : x ∈ V) : x ∈ Q.marks ↔ T.freq Q.rows x = 3 :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨V,v,i⟩,h⟩⟩

theorem marks_all (e : Q.Uniform) (k : l ∈ Q.rows) (v : V ∈ S.cols) :
    T.symbols l ∩ V ⊆ Q.marks := by
  intro x i
  obtain ⟨b,a⟩ := mem_inter.mp i
  rw [Q.marked v a]
  have into {C Z : Finset P} (c : C ∈ S.cols) (j : x ∈ C) (t : S.marksIn C Z l = 1) :
      x ∈ C ∩ Z := by
    rw [mark_symbol (Q.subset_rows k) c j b] at t
    exact mem_inter.mpr ⟨j,by by_contra n; simp [n] at t⟩
  obtain ⟨_,_,p,q,r⟩ := Q.mem_rows.mp k
  rw [Q.quad.covers] at v
  simp only [mem_insert,mem_singleton] at v
  rcases v with rfl|rfl|rfl|rfl
  · have pos : 0 < T.freq Q.rows x := card_pos.mpr ⟨l,mem_filter.mpr ⟨k,b⟩⟩
    exact (e.1 _ (Q.common_out k a b)).resolve_left (Nat.ne_of_gt pos)
  · exact Q.v_freq (into Q.quad.v a p)
  · exact Q.w_freq (into Q.quad.w a q)
  · exact Q.x_freq (into Q.quad.x a r)

theorem marks_three (e : Q.Uniform) (v : V ∈ S.cols) : (V ∩ Q.marks).card = 3 := by
  have eq : (∑ x ∈ V ∩ Q.marks, T.freq Q.rows x) = Q.rows.card :=
    freq_sum Q.subset_rows (mem_erase.mp v).2 inter_subset_left
      (fun _ k => subset_inter inter_subset_right (Q.marks_all e k v))
  have f (x) (i : x ∈ V ∩ Q.marks) : T.freq Q.rows x = 3 := (mem_filter.mp (mem_inter.mp i).2).2
  rw [sum_congr rfl f,
    sum_const,smul_eq_mul,Q.nine] at eq
  omega

theorem marks_pairs (e : Q.Uniform) (v : V ∈ S.cols) (w : W ∈ S.cols)
    (n : V ≠ W) (i : x ∈ V ∩ Q.marks) (j : y ∈ W ∩ Q.marks) :
    ∃! l, l ∈ Q.rows ∧ x ∈ T.symbols l ∧ y ∈ T.symbols l := by
  let B := T.fiber Q.rows x
  have sub : B ⊆ T.rows := (filter_subset _ _).trans Q.subset_rows
  have h : ∑ z ∈ W ∩ Q.marks, T.freq B z = (W ∩ Q.marks).card := by
    rw [freq_sum sub (mem_erase.mp w).2 inter_subset_left (fun _ k =>
      subset_inter inter_subset_right (Q.marks_all e (mem_filter.mp k).1 w)),Q.marks_three e w]
    exact (mem_filter.mp (mem_inter.mp i).2).2
  have le (z) (a : z ∈ W ∩ Q.marks) : T.freq B z ≤ 1 :=
    freq_le_one (filter_subset_filter _ Q.subset_rows) (mem_erase.mp v).2 (mem_erase.mp w).2
      n (mem_inter.mp i).1 (mem_inter.mp a).1
  simpa only [freq,fiber,B,card_eq_one_iff_existsUnique,mem_filter,and_assoc] using saturated le h j

def uniformArray (e : Q.Uniform) : T.Subarray S.extra Q.marks where
  rows := Q.rows
  sub := Q.subset_rows
  nine := Q.nine
  three := fun _ v n => Q.marks_three e (mem_erase.mpr ⟨n,v⟩)
  restrict := fun _ k _ v n => Q.marks_all e k (mem_erase.mpr ⟨n,v⟩)
  pairs := fun _ v n _ w m ne _ i _ j =>
    Q.marks_pairs e (mem_erase.mpr ⟨n,v⟩) (mem_erase.mpr ⟨m,w⟩) ne i j
  fifth := fun _ i => by simpa only [freq,fiber,card_eq_one_iff_existsUnique,mem_filter] using e.2 _ i

theorem uniform_lines (reg : S.Regular) (e : Q.Uniform) :
    ∀ V ∈ S.cols, S.Straight Q.marks V o := by
  have same {V Y : Finset P} (v : V ∈ S.cols) (j : Y ∈ D) (s : ∀ z ∈ V ∩ Y, T.freq Q.rows z = 3) :
      S.Straight Q.marks V o := by
    obtain ⟨A⟩ := Q.parts.small _ j
    obtain ⟨a,t,p,k⟩ := Q.lines _ j _ v
    have eq : V ∩ Y = V ∩ Q.marks := by
      refine eq_of_subset_of_card_le (fun z i =>
        mem_inter.mpr ⟨(mem_inter.mp i).1,(Q.marked v (mem_inter.mp i).1).mpr (s _ i)⟩) ?_
      rw [Q.marks_three e v,A.three _ (mem_erase.mp v).2 (mem_erase.mp v).1]
    refine ⟨a,t,p,(full_iff (Q.uniformArray e) v a p).mpr ?_⟩
    rw [← eq]
    exact (full_iff A v a p).mp k
  exact reg _ (Q.uniformArray e) _ Q.quad.v _ Q.quad.w Q.quad.vw o o
    (same Q.quad.v Q.i (fun _ i => Q.v_freq i)) (same Q.quad.w Q.j (fun _ i => Q.w_freq i))

end TomarPencil.TD.Skeleton.Selection
