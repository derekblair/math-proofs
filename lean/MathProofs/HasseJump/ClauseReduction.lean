import MathProofs.HasseJump.ClauseMatrix
import MathProofs.HasseJump.ClauseBijection
import MathProofs.HasseJump.CliqueClauses

/-! # Parsimonious completeness of ordinary clique counting -/

namespace HasseJump.WeightedCNF
open HasseTreedepth Param Finset

private theorem inverse_map {X Y : Type} (e : X ≃ Y) (s : Finset X) :
    (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
  ext i
  simp only [mem_map]
  constructor
  · rintro ⟨_,⟨a,h,rfl⟩,eq⟩
    change e.symm (e a) = i at eq
    rw [e.symm_apply_apply] at eq
    exact eq ▸ h
  · exact fun h => ⟨e i,⟨i,h,rfl⟩,e.symm_apply_apply i⟩

theorem number_count {V : Type} [FinEnum V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Nat.card (Cliques G k) = Nat.card (Cliques (GraphCode.ofGraph G).graph k) := by
  let e := FinEnum.equiv (α := V)
  apply Nat.card_congr
  refine ⟨fun t => ⟨t.val.map e.toEmbedding,IsNClique_map' t.property ?_⟩,
    fun t => ⟨t.val.map e.symm.toEmbedding,IsNClique_map' t.property ?_⟩,
    fun t => Subtype.ext (inverse_map e t.val),fun t => Subtype.ext (inverse_map e.symm t.val)⟩
  · intro x _ y _ h
    exact (GraphCode.adj_ofGraph G (e x) (e y)).mpr (by simpa [e] using h)
  · intro x _ y _ h
    exact (GraphCode.adj_ofGraph G x y).mp h

variable {w : ℕ}

theorem toClique_count (hw : 1 ≤ w) (x : Input w) :
    (weighted w).value x = cliques.value (toClique x) :=
  (model_count hw x.property x.val.1).trans (number_count _ _)

theorem clique_size (x : GraphCode × ℕ) : clique.size x ≤ csize x := by
  change x.1.m + x.2 ≤ csize x.1 + (x.2+1) + 1
  have := x.1.m_le_csize
  omega

noncomputable def hardness (M : CostModel) (hw : 1 ≤ w) : Parsimonious M (weighted w) cliques := by
  have h := pts_toClique (M := M) w
  refine Parsimonious.ofMap (P := weighted w) (Q := cliques) (toClique (w := w)) (toClique_count hw)
    (FPTComputable.of_pt h.1 PolyIn.self) (fun k => wcsKW 1 k w) (fun _ => le_rfl) ?_
  obtain ⟨c,e,b⟩ := h.2
  exact ⟨fun _ => c,e,fun x => (clique_size (toClique x)).trans (b x)⟩

theorem cliques_hard {M : CostModel} {P : Problem} (h : SharpW1 M P) :
    Nonempty (Parsimonious M P cliques) := by
  obtain ⟨_,hw,⟨r⟩⟩ := h
  exact ⟨r.trans (hardness M hw)⟩

theorem cliques_complete (M : CostModel) :
    SharpW1 M cliques ∧ ∀ P, SharpW1 M P → Nonempty (Parsimonious M P cliques) :=
  ⟨cliques_mem M,fun _ h => cliques_hard h⟩

end HasseJump.WeightedCNF
