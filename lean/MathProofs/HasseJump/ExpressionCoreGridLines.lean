import MathProofs.HasseJump.ExpressionCoreGridBase

/-! # A balanced grid cut has large binary rank

If fewer than a third of the rows are mixed, each side occupies
an entire row, so every column is mixed. In either direction take
one crossing edge from each mixed line of the more frequent parity.
These edges index an identity submatrix of the ambient cut matrix.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open HasseTreedepth Param Finset
open Probe (cutRank crossMatrix)

variable {m h : ℕ} {V : Type} [DecidableEq V]

private def mixed (f : Fin m × Fin m → V) (S : Finset V) : Finset (Fin m) :=
  univ.filter fun i => (∃ j, f (i,j) ∈ S) ∧ (∃ j, f (i,j) ∉ S)

private theorem beyond (size : m = 6*h) (f : Fin m × Fin m → V) (S : Finset V)
    (large : m*m ≤ 3 * (cells f ∩ S).card) (A : Finset (Fin m)) (few : A.card < 2*h) :
    ∃ i ∉ A, ∃ j, f (i,j) ∈ S := by
  by_contra no
  have sub : cells f ∩ S ⊆ (A ×ˢ (univ : Finset (Fin m))).image f := by
    intro x hx
    obtain ⟨hx,inS⟩ := mem_inter.mp hx
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hx
    have hi : i ∈ A := Classical.byContradiction fun out => no ⟨i,out,j,inS⟩
    exact mem_image_of_mem _ (mem_product.mpr ⟨hi,mem_univ _⟩)
  have le := (card_le_card sub).trans card_image_le
  rw [card_product,card_univ,Fintype.card_fin] at le
  have lt := Nat.mul_lt_mul_of_pos_right (show 3 * A.card < m by omega) (show 0 < m by omega)
  rw [Nat.mul_assoc] at lt
  omega

private theorem crossing (c : Fin m → Prop) (yes : ∃ i, c i) (no : ∃ j, ¬ c j) :
    ∃ i j, c i ∧ ¬ c j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  by_contra none
  have step (i j : Fin m) (e : i.val + 1 = j.val) : c i ↔ c j :=
    ⟨fun hi => Classical.byContradiction fun hj => none ⟨i,j,hi,hj,.inl e⟩,
     fun hj => Classical.byContradiction fun hi => none ⟨j,i,hj,hi,.inr e⟩⟩
  obtain ⟨i,hi⟩ := yes
  obtain ⟨j,hj⟩ := no
  have pos : 0 < m := Nat.zero_lt_of_lt i.isLt
  have same (n : ℕ) (lt : n < m) : c ⟨n,lt⟩ ↔ c ⟨0,pos⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have prev : n < m := Nat.lt_of_succ_lt lt
      exact (step ⟨n,prev⟩ ⟨n+1,lt⟩ rfl).symm.trans (ih prev)
  exact hj ((same _ j.isLt).mpr ((same _ i.isLt).mp hi))

private theorem parity (A : Finset (Fin m)) (many : 2*h ≤ A.card) :
    ∃ I : Finset (Fin m), I ⊆ A ∧ h ≤ I.card ∧
      ∀ i ∈ I, ∀ j ∈ I, i.val % 2 = j.val % 2 := by
  let E := A.filter fun i => i.val % 2 = 0
  let O := A.filter fun i => ¬ i.val % 2 = 0
  have total : E.card + O.card = A.card :=
    card_filter_add_card_filter_not (fun i : Fin m => i.val % 2 = 0)
  by_cases le : h ≤ E.card
  · exact ⟨E,filter_subset _ _,le,fun _ i _ j =>
      (mem_filter.mp i).2.trans (mem_filter.mp j).2.symm⟩
  refine ⟨O,filter_subset _ _,by omega,fun i hi j hj => ?_⟩
  have a : ¬ i.val % 2 = 0 := (mem_filter.mp hi).2
  have b : ¬ j.val % 2 = 0 := (mem_filter.mp hj).2
  omega

private theorem rows [Fintype V] (G : V → V → Prop) [DecidableRel G]
    (f : Fin m × Fin m → V) (adj : ∀ x y, G (f x) (f y) ↔ Adj x y)
    (S : Finset V) (many : 2*h ≤ (mixed f S).card) : h ≤ cutRank G S := by
  obtain ⟨I,sub,big,par⟩ := parity _ many
  have edge (i : ↥I) : ∃ a b : Fin m, f (i.val,a) ∈ S ∧ f (i.val,b) ∉ S ∧
      (a.val + 1 = b.val ∨ b.val + 1 = a.val) := by
    obtain ⟨yes,no⟩ := (mem_filter.mp (sub i.property)).2
    exact crossing (fun x => f (i.val,x) ∈ S) yes no
  choose a b e using edge
  let row (i : ↥I) : ↥S := ⟨f (i.val,a i),(e i).1⟩
  let col (i : ↥I) : ↥(univ \ S) := ⟨f (i.val,b i),mem_sdiff.mpr ⟨mem_univ _,(e i).2.1⟩⟩
  let M := crossMatrix G S (univ \ S)
  have ident : M.submatrix row col = 1 := by
    apply Matrix.ext
    intro i j
    have same : G (f (i.val,a i)) (f (j.val,b j)) ↔ i = j := by
      rw [adj]
      constructor
      · rintro (⟨eq,_⟩ | ⟨_,near⟩)
        · exact Subtype.ext eq
        · have := par i.val i.property j.val j.property
          dsimp only at near
          omega
      · rintro rfl
        exact .inl ⟨rfl,(e i).2.2⟩
    simp only [Matrix.submatrix_apply,M,crossMatrix,Matrix.of_apply,row,col,same,Matrix.one_apply]
  have le := M.rank_submatrix_le row col
  rw [ident,Matrix.rank_one,Fintype.card_coe] at le
  exact big.trans le

/-- The grid may be part of a larger cover graph. Only the induced
adjacencies on its cells matter for the minor. -/
theorem rank_bound (size : m = 6*h) {p : Poset} (f : Fin m × Fin m → Fin p.code.N)
    (inj : Function.Injective f) (adj : ∀ x y, Profiles.target false p (f x) (f y) ↔ Adj x y)
    (S : Finset (Fin p.code.N)) (lo : m*m ≤ 3 * (cells f ∩ S).card)
    (hi : 3 * (cells f ∩ S).card ≤ 2*(m*m)) : h ≤ cutRank (Profiles.target false p) S := by
  by_cases many : 2*h ≤ (mixed f S).card
  · exact rows _ _ adj S many
  have total := Probe.partition (cells f) S
  have count : (cells f).card = m*m := by
    rw [cells,card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_fin]
  have other : m*m ≤ 3 * (cells f ∩ (univ \ S)).card := by omega
  obtain ⟨a,ha,i,hi⟩ := beyond size f S lo _ (lt_of_not_ge many)
  obtain ⟨b,hb,j,hj⟩ := beyond size f (univ \ S) other _ (lt_of_not_ge many)
  let g := fun v : Fin m × Fin m => f v.swap
  have rotated (x y) : Profiles.target false p (g x) (g y) ↔ Adj x y :=
    (adj x.swap y.swap).trans or_comm
  have all : mixed g S = univ := by
    apply eq_univ_of_forall
    intro k
    have yes : f (a,k) ∈ S := by
      by_contra out
      exact ha (mem_filter.mpr ⟨mem_univ _,⟨i,hi⟩,k,out⟩)
    have no : f (b,k) ∉ S := fun inside =>
      hb (mem_filter.mpr ⟨mem_univ _,⟨k,inside⟩,j,(mem_sdiff.mp hj).2⟩)
    exact mem_filter.mpr ⟨mem_univ _,⟨a,yes⟩,b,no⟩
  exact rows _ _ rotated S (by rw [all,card_univ,Fintype.card_fin]; omega)

end HasseJump.Clique.Search.Cores.Traces.Grid
