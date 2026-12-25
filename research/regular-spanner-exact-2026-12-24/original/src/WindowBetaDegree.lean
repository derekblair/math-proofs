import WindowBetaBlocks
open Finset Classical
namespace ShapeReduction
theorem beta_block_cross {d β s a:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (N:(Fin a⊕Fin β)↪Fin d)
 (x:Option (Fin β)⊕Fin s) (y:Fin a⊕Fin β):
 blockCross (betaR L) (betaX N) (L x) (N y)↔(match x,y with
 | .inl none,.inl _=>True
 | .inr _,.inl _=>True
 | .inl (some i),.inr j=>i=j
 | _,_=>False):=by
  unfold blockCross
  simp_rw [betaR_mem,betaX_mem]
  rcases x with (i|i)|x <;> rcases y with y|y <;> simp [eq_comm]
  · exact ⟨none,trivial,trivial⟩
  · rintro (i|i) <;> simp
theorem beta_block_short_left {d β s a:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (N:(Fin a⊕Fin β)↪Fin d)
 (x:Option (Fin β)⊕Fin s):
 blockShort (betaR L) (betaX N) (.inl (L x))=match x with
 | .inl (some _)=>1
 | _=>a:=by
  rcases x with (i|i)|x
  · rw [blockShort_left _ _ (betaR_disjoint L) none _ ((betaR_mem L (.inl none) none).mpr rfl),betaX_card]
    rfl
  · rw [blockShort_left _ _ (betaR_disjoint L) (some i) _ ((betaR_mem L (.inl (some i)) (some i)).mpr rfl),betaX_card]
    rfl
  · rw [blockShort_left _ _ (betaR_disjoint L) none _ ((betaR_mem L (.inr x) none).mpr trivial),betaX_card]
    rfl
theorem beta_block_short_right {d β s a:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (N:(Fin a⊕Fin β)↪Fin d)
 (x:Fin a⊕Fin β):
 blockShort (betaR L) (betaX N) (.inr (N x))=match x with
 | .inl _=>s+1
 | .inr _=>1:=by
  rcases x with x|x
  · rw [blockShort_right _ _ (betaX_disjoint N) none _ ((betaX_mem N (.inl x) none).mpr trivial),betaR_card]
    rfl
  · rw [blockShort_right _ _ (betaX_disjoint N) (some x) _ ((betaX_mem N (.inr x) (some x)).mpr rfl),betaR_card]
    rfl
theorem beta_block_star_support {d β s a:ℕ} (L:(Option (Fin β)⊕Fin s)↪Fin d) (N:(Fin a⊕Fin β)↪Fin d)
 (x y:Fin d⊕Fin d)
 (h:multiStar (fun i=>(betaR L i).disjSum (betaX N i)) (fun i=>Sum.inl (L (.inl i))) x y):
 (∃ i,x=Sum.inl (L (.inl i)) ∧ y∈(betaR L i).disjSum (betaX N i))∨
 (∃ i,y=Sum.inl (L (.inl i)) ∧ x∈(betaR L i).disjSum (betaX N i)):=by
  obtain ⟨i,hi⟩:=h
  rcases hi.2.2.2 with h|h
  · exact Or.inl ⟨i,h,hi.2.1⟩
  · exact Or.inr ⟨i,h,hi.1⟩
#print axioms beta_block_cross
#print axioms beta_block_short_left
#print axioms beta_block_short_right
end ShapeReduction
