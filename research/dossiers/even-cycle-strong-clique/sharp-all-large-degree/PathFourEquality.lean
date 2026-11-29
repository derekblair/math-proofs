import PathDensityTheorem

namespace StrongCliqueWeighted.PathDensity
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Equality in the P5-free Erdős–Gallai bound splits off a complete
four-vertex component, with equality on the remaining vertices. -/
theorem path_four_equality_split (B : SimpleGraph V) [DecidableRel B.Adj]
    (S : Finset V) (hS : S.Nonempty)
    (hno : ∀ l, InSetPath B.Adj S l → l.length ≤ 4)
    (heq : 2*(insideEdges B.edgeFinset S).card = S.card*3) :
    ∃ C : Finset V, C ⊆ S ∧ C.card = 4 ∧
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → B.Adj a b) ∧
      (∀ a ∈ C, ∀ b ∈ S, B.Adj a b → b ∈ C) ∧
      2*(insideEdges B.edgeFinset (S \ C)).card = (S \ C).card*3 := by
  classical
  have hdeg (v : V) (hv : v ∈ S) : 2 ≤ (S.filter (B.Adj v)).card := by
    let T := S.erase v
    have hn := erdos_gallai_path_in_finset B T 3 (by
      intro l hl
      exact hno l ⟨hl.1,hl.2.1,fun x hx ↦ Finset.erase_subset v S (hl.2.2 x hx)⟩)
    have ht : T.card = S.card-1 := Finset.card_erase_of_mem hv
    have hpos := Finset.card_pos.mpr hS
    have hb := inside_card_add_vertex_le B S v hv
    change (insideEdges B.edgeFinset S).card ≤
      (insideEdges B.edgeFinset T).card+(S.filter (B.Adj v)).card at hb
    omega
  obtain ⟨l,hl,hmax⟩ := exists_longest_path_in B.Adj S
  have hnon : l ≠ [] := by
    obtain ⟨a,ha⟩ := hS
    have h : InSetPath B.Adj S [a] := by simpa [InSetPath] using ha
    have hh := hmax [a] h
    intro he
    simp [he] at hh
  obtain ⟨x,t,rfl⟩ := List.exists_cons_of_ne_nil hnon
  have hls := hno _ hl
  let y := (x::t).getLast (by simp)
  have hxS : x ∈ S := hl.2.2 x (by simp)
  have hyS : y ∈ S := hl.2.2 y (List.getLast_mem _)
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
  have hCh : ∀ a ∈ C, ∀ b ∈ S, B.Adj a b → b ∈ C := by
    intro a ha b hb hab
    exact List.mem_toFinset.mpr (closed_longest_path_no_exit B.Adj S w hc hwP hwM
      a (List.mem_toFinset.mp ha) b hb hab.symm)
  have hs := inside_card_split_no_cross B S C hC hCh
  change (insideEdges B.edgeFinset S).card ≤
    (insideEdges B.edgeFinset C).card + (insideEdges B.edgeFinset T).card at hs
  have hsub := insideEdges_subset_internalPairs B C
  have hc' := Finset.card_le_card hsub
  rw [internalPairs_card] at hc'
  have ht := erdos_gallai_path_in_finset B T 3 (by
    intro l hl
    exact hno l ⟨hl.1,hl.2.1,fun x hx ↦ Finset.sdiff_subset (hl.2.2 x hx)⟩)
  have hcc : C.card = 4 := by
    have hn : 1 ≤ C.card := by rw [hClen]; simp
    have hh : C.card=1 ∨ C.card=2 ∨ C.card=3 ∨ C.card=4 := by omega
    rcases hh with h|h|h|h
    · rw [h] at hc'
      have h' : (1 : ℕ).choose 2 = 0 := by decide
      omega
    · rw [h] at hc'
      have h' : (2 : ℕ).choose 2 = 1 := by decide
      omega
    · rw [h] at hc'
      have h' : (3 : ℕ).choose 2 = 3 := by decide
      omega
    · exact h
  rw [hcc,show (4 : ℕ).choose 2 = 6 by decide] at hc'
  have hE : (insideEdges B.edgeFinset C).card = 6 := by omega
  have hequal : insideEdges B.edgeFinset C = internalPairs C := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [internalPairs_card,hcc,hE] <;> decide
  refine ⟨C,hC,hcc,?_,hCh,by change 2*(insideEdges B.edgeFinset T).card = T.card*3; omega⟩
  intro a ha b hb hab
  have hmem : s(a,b) ∈ internalPairs C := by
    apply mem_internalPairs.mpr
    refine ⟨?_, by simpa using hab⟩
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl|rfl
    · exact ha
    · exact hb
  rw [← hequal] at hmem
  exact SimpleGraph.mem_edgeFinset.mp (mem_insideEdges.mp hmem).1

#print axioms path_four_equality_split
end StrongCliqueWeighted.PathDensity
