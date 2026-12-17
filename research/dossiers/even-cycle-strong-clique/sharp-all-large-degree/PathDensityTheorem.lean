import PathDensityOverlap

namespace StrongCliqueWeighted.PathDensity

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem inside_card_add_vertex_le (B : SimpleGraph V) [DecidableRel B.Adj]
    (S : Finset V) (a : V) (ha : a ∈ S) :
    (insideEdges B.edgeFinset S).card ≤
      (insideEdges B.edgeFinset (S.erase a)).card + (S.filter (B.Adj a)).card := by
  classical
  let T := S.erase a
  have haT : a ∉ T := by simp [T]
  have hST : insert a T = S := Finset.insert_erase ha
  have hj : incEdges B.edgeFinset a ∩ hitEdges B.edgeFinset T ⊆
      (S.filter (B.Adj a)).image (fun b ↦ s(a,b)) := by
    intro e he
    obtain ⟨heE,hae⟩ := mem_incEdges.mp (Finset.mem_inter.mp he).1
    obtain ⟨_, b, hbT, hbe⟩ := mem_hitEdges.mp (Finset.mem_inter.mp he).2
    have hne : a ≠ b := fun he ↦ haT (he.symm ▸ hbT)
    have heb : e = s(a,b) := by
      induction e using Sym2.ind with
      | h x y =>
        rcases Sym2.mem_iff.mp hae with hax | hay <;>
          rcases Sym2.mem_iff.mp hbe with hbx | hby
        · exact (hne (hax.trans hbx.symm)).elim
        · subst x; subst y; rfl
        · subst x; subst y; exact Sym2.eq_swap
        · exact (hne (hay.trans hby.symm)).elim
    exact Finset.mem_image.mpr ⟨b,
      Finset.mem_filter.mpr ⟨Finset.erase_subset a S hbT,
        SimpleGraph.mem_edgeFinset.mp (heb ▸ heE)⟩,heb.symm⟩
  have h := (Finset.card_le_card hj).trans Finset.card_image_le
  have happ := inside_insert B.edgeFinset T a haT (ambient_no_diagonal B)
  rw [hST] at happ
  rw [happ]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left h _)

theorem inside_card_split_no_cross (B : SimpleGraph V) [DecidableRel B.Adj]
    (S C : Finset V) (hC : C ⊆ S)
    (hno : ∀ a ∈ C, ∀ b ∈ S, B.Adj a b → b ∈ C) :
    (insideEdges B.edgeFinset S).card ≤
      (insideEdges B.edgeFinset C).card + (insideEdges B.edgeFinset (S \ C)).card := by
  have hs : insideEdges B.edgeFinset S ⊆
      insideEdges B.edgeFinset C ∪ insideEdges B.edgeFinset (S \ C) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨hE,hS⟩ := mem_insideEdges.mp he
      have ha := hS a (by simp)
      have hb := hS b (by simp)
      have hA : B.Adj a b := SimpleGraph.mem_edgeFinset.mp hE
      have hh : a ∈ C ↔ b ∈ C :=
        ⟨fun h ↦ hno a h b hb hA,fun h ↦ hno b h a ha hA.symm⟩
      by_cases h : a ∈ C
      · exact Finset.mem_union_left _ (mem_insideEdges.mpr ⟨hE,by
          intro v hv
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact h
          · exact hh.mp h⟩)
      · exact Finset.mem_union_right _ (mem_insideEdges.mpr ⟨hE,by
          intro v hv
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨ha,h⟩
          · exact Finset.mem_sdiff.mpr ⟨hb,fun h' ↦ h (hh.mpr h')⟩⟩)
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

theorem twice_choose_two_nat (n : ℕ) : 2*n.choose 2 = n*(n-1) := by
  by_cases h : n = 0
  · simp [h]
  · have hh := int_two_choose_two n
    have he : ((n-1 : ℕ) : ℤ) = (n : ℤ)-1 := Nat.cast_sub (by omega)
    rw [← he] at hh
    exact_mod_cast hh

/-- Erdős–Gallai path bound, in induced-edge form and without division.
If every simple path supported in I has at most d+1 vertices, then
twice the number of induced edges is at most d times |I|. -/
theorem erdos_gallai_path_in_finset (B : SimpleGraph V) [DecidableRel B.Adj]
    (I : Finset V) (d : ℕ)
    (hno : ∀ l, InSetPath B.Adj I l → l.length ≤ d+1) :
    2*(insideEdges B.edgeFinset I).card ≤ I.card*d := by
  classical
  have aux : ∀ n (S : Finset V), S.card = n → S ⊆ I →
      2*(insideEdges B.edgeFinset S).card ≤ S.card*d := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hn hSI
      by_cases hS0 : S = ∅
      · subst S
        have he : insideEdges B.edgeFinset ∅ = ∅ := by
          ext e
          induction e using Sym2.ind with
          | h a b =>
            constructor
            · intro h
              exact (Finset.notMem_empty a ((mem_insideEdges.mp h).2 a (by simp))).elim
            · simp
        simp [he]
      by_cases hlow : ∃ a ∈ S, 2*(S.filter (B.Adj a)).card ≤ d
      · obtain ⟨a,ha,hd⟩ := hlow
        let T := S.erase a
        have ht : T.card = S.card-1 := Finset.card_erase_of_mem ha
        have hpos : 0 < S.card := Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr hS0)
        have hsub : T ⊆ I := (Finset.erase_subset a S).trans hSI
        have hh := ih T.card (by omega) T rfl hsub
        have hb := inside_card_add_vertex_le B S a ha
        change (insideEdges B.edgeFinset S).card ≤
          (insideEdges B.edgeFinset T).card + (S.filter (B.Adj a)).card at hb
        have hs : T.card+1 = S.card := by omega
        have hsum := congrArg (· * d) hs
        rw [Nat.add_mul,Nat.one_mul] at hsum
        omega
      · obtain ⟨l,hl,hmax⟩ := exists_longest_path_in B.Adj S
        have hnon : l ≠ [] := by
          obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
          have h : InSetPath B.Adj S [a] := by simpa [InSetPath] using ha
          have hh := hmax [a] h
          intro he
          simp [he] at hh
        obtain ⟨x,t,rfl⟩ := List.exists_cons_of_ne_nil hnon
        have hls : (x::t).length ≤ d+1 := hno _
          ⟨hl.1,hl.2.1,fun a ha ↦ hSI (hl.2.2 a ha)⟩
        let y := (x::t).getLast (by simp)
        have hxS : x ∈ S := hl.2.2 x (by simp)
        have hyS : y ∈ S := hl.2.2 y (List.getLast_mem _)
        have hdeg (a : V) (ha : a ∈ S) : d < 2*(S.filter (B.Adj a)).card := by
          by_contra h
          exact hlow ⟨a,ha,by omega⟩
        obtain ⟨w,hw,hc⟩ := longest_path_closes_of_endpoint_sum B.Adj
          (fun _ _ h ↦ h.symm) (fun _ h ↦ h.ne rfl) S x t hl hmax
          (by have hx := hdeg x hxS; have hy := hdeg y hyS; dsimp [y] at hy; omega)
        have hwP : InSetPath B.Adj S w :=
          ⟨hw.nodup_iff.mpr hl.1,hc.1,fun a ha ↦ hl.2.2 a (hw.mem_iff.mp ha)⟩
        have hwM : ∀ t, InSetPath B.Adj S t → t.length ≤ w.length := by
          intro t ht
          rw [hw.length_eq]
          exact hmax t ht
        let C := w.toFinset
        let T := S \ C
        have hC : C ⊆ S := fun a ha ↦ hwP.2.2 a (List.mem_toFinset.mp ha)
        have hTC : T.card = S.card-C.card := Finset.card_sdiff_of_subset hC
        have hCs : C.card ≤ S.card := Finset.card_le_card hC
        have hClen : C.card = (x::t).length := by
          change w.toFinset.card = _
          rw [List.toFinset_card_of_nodup hwP.1,hw.length_eq]
        have hTI : T ⊆ I := Finset.Subset.trans Finset.sdiff_subset hSI
        have hCh : ∀ a ∈ C, ∀ b ∈ S, B.Adj a b → b ∈ C := by
          intro a ha b hb hab
          exact List.mem_toFinset.mpr (closed_longest_path_no_exit B.Adj S w hc hwP hwM
            a (List.mem_toFinset.mp ha) b hb hab.symm)
        have hs := inside_card_split_no_cross B S C hC hCh
        change (insideEdges B.edgeFinset S).card ≤
          (insideEdges B.edgeFinset C).card + (insideEdges B.edgeFinset T).card at hs
        have hc' := Finset.card_le_card (insideEdges_subset_internalPairs B C)
        rw [internalPairs_card] at hc'
        have hdC := Nat.mul_le_mul_left C.card (show C.card-1 ≤ d by omega)
        have ht := ih T.card (by simp only [List.length_cons] at hClen; omega) T rfl hTI
        have hcs : C.card+T.card = S.card := by omega
        have hmul := congrArg (· * d) hcs
        rw [Nat.add_mul] at hmul
        have hcc := twice_choose_two_nat C.card
        omega
  exact aux I.card I rfl (Finset.Subset.refl _)

#print axioms erdos_gallai_path_in_finset
end StrongCliqueWeighted.PathDensity
